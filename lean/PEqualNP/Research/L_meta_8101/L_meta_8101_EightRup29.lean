import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup28

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d16712 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 155 ∨ v 62 ∨ v 14 ∨ ¬ v 27 ∨ v 74 ∨ v 120 ∨ v 156 ∨ v 80 ∨ v 59 ∨ ¬ v 6 ∨ v 76 ∨ v 151 ∨ v 115 ∨ v 25 ∨ v 18 ∨ v 17 ∨ ¬ v 70 ∨ v 71 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b153 : v 153 := u20x0 (d16710 v h) b189 b155 b62 b14 (neg2 b27) b74 b120 b156 b80 b59 (neg2 b6) b76 b115 b77 b18 b73 (neg2 b70) b71 b118
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b34 : v 34 := u17x0 (d16711 v h) (neg2 b158) (neg2 b153) b189 (neg2 b8) (neg2 b63) (neg2 b27) b74 b80 (neg2 b6) b76 b151 b115 b25 b18 b73 b33
  have b39 : v 39 := u11x0 (d16708 v h) (neg2 b34) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76 b77 b73
  have b58 : ¬ v 58 := u4x2 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b63)
  have b2 : ¬ v 2 := u10x0 (d16709 v h) (neg2 b39) (neg2 b34) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b93 : v 93 := u7x1 (d9841 v h) (neg2 b107) b58 b59 b155 b18 b2
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b72 : v 72 := u5x4 h.g20.c2863 b58 (neg2 b93) b62 b71
  have b50 : v 50 := u5x3 h.g35.c4464 b18 b127 (neg2 b158) b58
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b55 : ¬ v 55 := u4x3 h.g7.c656 (neg2 b34) (neg2 b39) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50)
  exact u5x5 h.g19.c2580 b51 b73 b74 b55 b76

theorem d16713 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 74 ∨ ¬ v 6 ∨ v 76 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b47 : ¬ v 47 := u4x1 h.g8.c734 (neg2 b41) (neg2 b57) (neg2 b63)
  exact u5x5 h.g18.c2255 b43 b73 b74 b47 b76

theorem d16714 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 47 ∨ ¬ v 42 ∨ ¬ v 8 ∨ v 101 ∨ ¬ v 27 ∨ v 74 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 77 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b39 : v 39 := u11x0 (d16708 v h) (neg2 b34) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76 b77 b73
  exact u4x4 h.g7.c628 (neg2 b34) (neg2 b39) (neg2 b42) (neg2 b47)

theorem d16715 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 34 ∨ ¬ v 4 ∨ v 189 ∨ ¬ v 8 ∨ v 59 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : ¬ v 2 := u7x4 (d16690 v h) (neg2 b4) (neg2 b8) b189 b153 b59 (neg2 b6)
  exact u5x5 h.g34.c4420 b2 b34 b153 b189 b225

theorem d16716 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 62 ∨ v 14 ∨ ¬ v 27 ∨ v 74 ∨ v 120 ∨ v 156 ∨ v 80 ∨ v 59 ∨ ¬ v 6 ∨ v 76 ∨ v 151 ∨ v 115 ∨ v 25 ∨ v 18 ∨ v 17 ∨ ¬ v 70 ∨ v 71 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b155 : v 155 := u20x1 (d16712 v h) b189 b62 b14 (neg2 b27) b74 b120 b156 b80 b59 (neg2 b6) b76 b151 b115 b25 b18 b17 (neg2 b70) b71 b33
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b43 : ¬ v 43 := u4x3 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42)
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b34 : ¬ v 34 := u12x0 (d16714 v h) (neg2 b47) (neg2 b42) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76 b77 b73
  have b153 : v 153 := u7x0 (d16715 v h) b34 (neg2 b4) b189 (neg2 b8) b59 (neg2 b6)
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b158 : ¬ v 158 := u17x1 (d16711 v h) b34 (neg2 b153) b189 (neg2 b8) (neg2 b63) (neg2 b27) b74 b80 (neg2 b6) b76 b151 b115 b25 b18 b73 b33
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 (d12724 v h) (neg2 b267) (neg2 b261)

theorem d16717 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 41 ∨ v 28 ∨ v 25 ∨ v 17 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b342 : v 342 := u5x2 h.g52.c7124 (neg2 b79) b341 b343 b344
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  exact u3x3 h.g52.c7104 (neg2 b342) (neg2 b168) b28

theorem d16718 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 153 ∨ ¬ v 62 ∨ v 189 ∨ ¬ v 8 ∨ v 101 ∨ ¬ v 63 ∨ v 74 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 25 ∨ v 73 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b27 : v 27 := u5x0 h.g14.c1683 b73 b74 (neg2 b79) b76
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b13 : v 13 := u9x0 (d16705 v h) (neg2 b2) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b11 : ¬ v 11 := u4x0 h.g2.c194 (neg2 b13) (neg2 b62) (neg2 b63)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b39 : ¬ v 39 := u4x1 h.g8.c698 (neg2 b38) (neg2 b62) (neg2 b63)
  have b35 : v 35 := u5x0 h.g16.c1930 b73 b74 b39 b76
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b30 : ¬ v 30 := u4x1 h.g6.c520 (neg2 b27) (neg2 b35) (neg2 b38)
  have b78 : v 78 := u5x2 h.g16.c2011 b36 b77 b39 b80
  have b29 : v 29 := u5x1 h.g14.c1593 b25 b30 (neg2 b79) b68
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d16719 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 62 ∨ v 189 ∨ ¬ v 8 ∨ v 101 ∨ ¬ v 63 ∨ v 14 ∨ v 74 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 25 ∨ v 73 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b27 : v 27 := u5x0 h.g14.c1683 b73 b74 (neg2 b79) b76
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b34 : v 34 := u14x0 (d16718 v h) b153 (neg2 b62) b189 (neg2 b8) b101 (neg2 b63) b74 b80 (neg2 b6) b76 b25 b73 (neg2 b79)
  have b39 : v 39 := u11x0 (d16708 v h) (neg2 b34) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76 b77 b73
  have b38 : ¬ v 38 := u4x0 h.g8.c698 (neg2 b39) (neg2 b62) (neg2 b63)
  have b2 : ¬ v 2 := u10x0 (d16709 v h) (neg2 b39) (neg2 b34) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b13 : ¬ v 13 := u4x1 h.g2.c194 (neg2 b11) (neg2 b62) (neg2 b63)
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b68 : ¬ v 68 := u4x1 (d13914 v h) b14 b13 b2
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b78 : v 78 := u4x2 (d7904 v h) b80 b13 b7
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  exact u4x4 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34) (neg2 b37)

theorem d16720 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 6 ∨ v 76 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b25 : ¬ v 25 := u9x0 (d16672 v h) (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : v 75 := u12x0 (d16688 v h) b80 (neg2 b6) b76 b25 (neg2 b57) b18 b17 (neg2 b79) b71 (neg2 b3) b33
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b74 : ¬ v 74 := u12x0 (d16702 v h) b80 (neg2 b6) b76 (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b27 : v 27 := u5x0 h.g14.c1683 b73 b74 (neg2 b79) b76
  have b14 : ¬ v 14 := u7x3 (d12478 v h) (neg2 b57) (neg2 b3) b73 b76 (neg2 b6) b74
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b41 : ¬ v 41 := u7x0 (d16713 v h) b74 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b189 : ¬ v 189 := u6x0 (d16717 v h) b41 b28 b25 b17 (neg2 b79)
  have b62 : v 62 := u19x1 (d16716 v h) b189 b14 (neg2 b27) b74 b120 b156 b80 b59 (neg2 b6) b76 b151 b115 b25 b18 b17 (neg2 b70) b71 b33
  have b153 : v 153 := u14x0 (d16719 v h) (neg2 b62) b189 (neg2 b8) b101 (neg2 b63) b14 b74 b80 (neg2 b6) b76 b25 b73 (neg2 b79)
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b34 : v 34 := u17x0 (d16711 v h) (neg2 b158) (neg2 b153) b189 (neg2 b8) (neg2 b63) (neg2 b27) b74 b80 (neg2 b6) b76 b151 b115 b25 b18 b73 b33
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b39 : v 39 := u11x0 (d16708 v h) (neg2 b34) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76 b77 b73
  have b58 : ¬ v 58 := u4x2 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b63)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b50 : v 50 := u5x3 h.g35.c4464 b18 b127 (neg2 b158) b58
  have b55 : ¬ v 55 := u4x3 h.g7.c656 (neg2 b34) (neg2 b39) (neg2 b50)
  have b51 : v 51 := u5x0 h.g19.c2580 b73 b74 b55 b76
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b240 : v 240 := u5x4 h.g34.c4353 b25 b33 (neg2 b153) b49
  exact u4x4 (d9769 v h) (neg2 b153) (neg2 b240) b52 b49

theorem d16721 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 16 ∨ v 154 ∨ ¬ v 34 ∨ v 153 ∨ v 189 ∨ ¬ v 29 ∨ ¬ v 80 ∨ ¬ v 57 ∨ ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b4 : ¬ v 4 := u8x2 (d16666 v h) (neg2 b16) (neg2 b2) b153 b189 (neg2 b34) (neg2 b57) (neg2 b3)
  have b26 : ¬ v 26 := u7x5 (d9232 v h) (neg2 b29) b189 b225 b153 (neg2 b34) (neg2 b2)
  exact u7x7 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 (neg2 b79) b26 b154

theorem d16722 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 34 ∨ v 153 ∨ v 189 ∨ ¬ v 27 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d16723 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 76 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u9x0 (d16672 v h) (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b80 : v 80 := u11x0 (d16720 v h) (neg2 b6) b76 (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b114 : v 114 := u3x1 (d16324 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b74 : ¬ v 74 := u3x1 h.g23.c3204 (neg2 b114) b17
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b186 : ¬ v 186 := u3x0 h.g28.c3670 (neg2 b82) b33
  have b150 : ¬ v 150 := u3x0 h.g25.c3438 (neg2 b82) b33
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b27 : v 27 := u5x0 h.g14.c1684 b73 b74 (neg2 b79) (neg2 b80)
  have b75 : v 75 := u5x3 h.g21.c2899 b59 b73 b74 b76
  have b41 : ¬ v 41 := u7x0 (d16713 v h) b74 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b189 : ¬ v 189 := u4x0 (d16337 v h) b188 b186 b187
  have b153 : ¬ v 153 := u4x0 (d16319 v h) b152 b150 b151
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b155 : ¬ v 155 := u5x0 (d16668 v h) (neg2 b114) b101 (neg2 b70) (neg2 b3)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b4 : v 4 := u7x0 (d15391 v h) (neg2 b80) (neg2 b70) b118 (neg2 b79) b26 b154
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  exact u2x2 (d8047 v h) (neg2 b122) b2

theorem d16725 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 163 ∨ ¬ v 60 ∨ ¬ v 2 ∨ v 153 ∨ v 189 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b5 : ¬ v 5 := u4x1 h.g2.c176 (neg2 b2) (neg2 b58) (neg2 b59)
  have b7 : ¬ v 7 := u4x1 h.g2.c177 (neg2 b2) (neg2 b58) (neg2 b60)
  have b35 : v 35 := u5x1 h.g36.c4673 b5 (neg2 b163) b189 b225
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  exact u4x4 h.g8.c686 (neg2 b35) (neg2 b36) (neg2 b59) (neg2 b60)

theorem d16726 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 241 ∨ v 58 ∨ ¬ v 121 ∨ v 158 ∨ ¬ v 60 ∨ v 62 ∨ v 193 ∨ v 229 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 27 ∨ v 228 ∨ v 192 ∨ v 63 ∨ ¬ v 57 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b8 : ¬ v 8 := u4x1 h.g4.c339 (neg2 b3) (neg2 b57) (neg2 b60)
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b93 : ¬ v 93 := u5x1 h.g20.c2869 b58 b62 b63 b72
  have b61 : v 61 := u5x1 h.g21.c2896 b58 b62 b63 b72
  have b69 : v 69 := u5x1 h.g20.c2836 b58 b62 b71 b72
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b10 : ¬ v 10 := u4x1 h.g4.c340 (neg2 b3) (neg2 b57) (neg2 b61)
  have b29 : ¬ v 29 := u4x1 h.g7.c603 (neg2 b27) (neg2 b59) (neg2 b61)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b136 : ¬ v 136 := u3x1 h.g45.c6434 (neg2 b261) b10
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b37 : v 37 := u9x8 (d10768 v h) (neg2 b84) b206 b170 b242 b241 b205 b169 b136
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  exact u4x4 h.g8.c691 (neg2 b36) (neg2 b37) (neg2 b60) (neg2 b61)

theorem d16727 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 60 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 59 ∨ ¬ v 27 ∨ v 74 ∨ v 101 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b7 : ¬ v 7 := u4x1 h.g2.c182 (neg2 b5) (neg2 b59) (neg2 b60)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  exact u4x4 (d7904 v h) b80 b13 b78 b7

theorem d16728 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ v 4 ∨ ¬ v 60 ∨ v 62 ∨ v 193 ∨ v 229 ∨ ¬ v 84 ∨ v 119 ∨ ¬ v 2 ∨ v 153 ∨ v 189 ∨ ¬ v 59 ∨ ¬ v 27 ∨ v 120 ∨ v 228 ∨ v 192 ∨ v 63 ∨ v 101 ∨ ¬ v 57 ∨ v 265 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b58 : ¬ v 58 := u7x0 (d16725 v h) (neg2 b163) (neg2 b60) (neg2 b2) b153 b189 (neg2 b59)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : v 241 := u20x1 (d16726 v h) b4 b58 (neg2 b121) b158 (neg2 b60) b62 b193 b229 (neg2 b84) (neg2 b59) (neg2 b27) b228 b192 b63 (neg2 b57) (neg2 b79) (neg2 b70) b71 (neg2 b3)
  exact u2x2 h.g32.c4021 (neg2 b241) b94

theorem d16729 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 74 ∨ ¬ v 14 ∨ v 76 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b59 : v 59 := u5x0 h.g21.c2905 b73 b74 b63 b76
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  exact u5x5 h.g18.c2255 b43 b73 b74 b47 b76

theorem d16730 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 193 ∨ v 229 ∨ v 157 ∨ ¬ v 84 ∨ v 119 ∨ ¬ v 2 ∨ v 153 ∨ v 189 ∨ v 80 ∨ v 154 ∨ ¬ v 59 ∨ ¬ v 27 ∨ v 74 ∨ v 120 ∨ v 228 ∨ v 192 ∨ v 156 ∨ v 101 ∨ ¬ v 14 ∨ v 76 ∨ v 77 ∨ ¬ v 57 ∨ v 265 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b60 : v 60 := u5x0 h.g21.c3004 b77 b62 b63 b80
  have b13 : v 13 := u9x0 (d16727 v h) (neg2 b60) (neg2 b2) b80 (neg2 b59) (neg2 b27) b74 b101 b76
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b158 : v 158 := u25x0 (d16728 v h) b4 (neg2 b60) b62 b193 b229 (neg2 b84) b119 (neg2 b2) b153 b189 (neg2 b59) (neg2 b27) b120 b228 b192 b63 b101 (neg2 b57) b265 (neg2 b79) (neg2 b70) b71 (neg2 b3) b118
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d16731 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 29 ∨ ¬ v 62 ∨ v 68 ∨ ¬ v 59 ∨ ¬ v 27 ∨ ¬ v 75 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b22 : ¬ v 22 := u4x1 h.g5.c492 (neg2 b19) (neg2 b59) (neg2 b62)
  exact u5x5 h.g12.c1349 b17 b21 b22 (neg2 b75) b68

theorem d16732 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 27 ∨ v 74 ∨ v 120 ∨ v 228 ∨ v 192 ∨ v 156 ∨ v 101 ∨ ¬ v 75 ∨ ¬ v 14 ∨ v 160 ∨ v 76 ∨ v 25 ∨ ¬ v 57 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b41 : ¬ v 41 := u7x0 (d16729 v h) b74 (neg2 b14) b76 (neg2 b57) b73 (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b59 : v 59 := u5x0 h.g21.c2905 b73 b74 b63 b76
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b62 : v 62 := u29x0 (d16730 v h) b193 b229 b157 (neg2 b84) b119 (neg2 b2) b153 b189 b80 b154 (neg2 b59) (neg2 b27) b74 b120 b228 b192 b156 b101 (neg2 b14) b76 b77 (neg2 b57) b265 (neg2 b79) (neg2 b70) b71 (neg2 b3) b118
  have b30 : ¬ v 30 := u4x1 h.g7.c604 (neg2 b27) (neg2 b59) (neg2 b62)
  have b29 : v 29 := u5x1 h.g14.c1593 b25 b30 (neg2 b79) b68
  have b19 : ¬ v 19 := u8x0 (d16731 v h) (neg2 b29) (neg2 b62) b68 (neg2 b59) (neg2 b27) (neg2 b75) b17
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b155 : v 155 := u8x1 (d11105 v h) b88 b265 b156 b161 b160 b159 b154
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b47 : ¬ v 47 := u4x3 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42)
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b43 : v 43 := u5x0 h.g18.c2255 b73 b74 b47 b76
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d16733 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 60 ∨ ¬ v 34 ∨ v 80 ∨ ¬ v 59 ∨ ¬ v 27 ∨ v 74 ∨ v 101 ∨ v 76 ∨ v 77 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : v 35 := u5x0 h.g16.c1930 b73 b74 b39 b76
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b36 : ¬ v 36 := u4x1 h.g8.c686 (neg2 b35) (neg2 b59) (neg2 b60)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  exact u5x5 h.g16.c2011 b36 b77 b78 b39 b80

theorem d16734 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 39 ∨ ¬ v 60 ∨ ¬ v 34 ∨ v 80 ∨ ¬ v 59 ∨ ¬ v 27 ∨ v 74 ∨ v 101 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b13 : v 13 := u9x0 (d16727 v h) (neg2 b60) (neg2 b2) b80 (neg2 b59) (neg2 b27) b74 b101 b76
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d16735 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 34 ∨ v 80 ∨ ¬ v 27 ∨ v 6 ∨ v 76 ∨ v 77 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 70 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b59 : v 59 := u5x0 h.g21.c2905 b73 b74 b63 b76
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b8 : ¬ v 8 := u4x1 h.g4.c339 (neg2 b3) (neg2 b57) (neg2 b60)
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b19 : ¬ v 19 := u4x0 h.g5.c490 (neg2 b20) (neg2 b59) (neg2 b60)
  have b39 : v 39 := u11x0 (d16733 v h) (neg2 b60) (neg2 b34) b80 (neg2 b59) (neg2 b27) b74 b101 b76 b77 b73
  have b2 : ¬ v 2 := u10x0 (d16734 v h) (neg2 b39) (neg2 b60) (neg2 b34) b80 (neg2 b59) (neg2 b27) b74 b101 b76
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b194 : ¬ v 194 := u4x1 (d15659 v h) b18 (neg2 b158) b265
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b230 : ¬ v 230 := u12x0 (d10009 v h) b283 b367 b339 b365 b337 b281 b282 b338 b366 b74 b18
  have b43 : v 43 := u5x2 h.g36.c4709 b6 b122 b194 b230
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  exact u4x4 h.g8.c742 (neg2 b43) (neg2 b44) (neg2 b59) (neg2 b60)

theorem d16736 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 189 ∨ v 80 ∨ v 6 ∨ v 76 ∨ v 25 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b59 : v 59 := u5x0 h.g21.c2905 b73 b74 b63 b76
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b34 : v 34 := u23x0 (d16732 v h) b153 b189 b80 (neg2 b27) b74 b120 b228 b192 b156 b101 (neg2 b75) (neg2 b14) b160 b76 b25 (neg2 b57) b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b118
  have b60 : ¬ v 60 := u12x0 (d16735 v h) (neg2 b34) b80 (neg2 b27) b6 b76 b77 (neg2 b57) b18 b17 (neg2 b70) (neg2 b3)
  have b78 : v 78 := u5x2 h.g21.c2986 b60 b77 b63 b80
  have b62 : v 62 := u5x2 h.g21.c3004 b60 b77 b63 b80
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b30 : ¬ v 30 := u4x1 h.g7.c604 (neg2 b27) (neg2 b59) (neg2 b62)
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b29 : ¬ v 29 := u6x5 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b27)
  exact u5x5 h.g14.c1593 b25 b29 b30 (neg2 b79) b68

theorem d16737 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 158 ∨ ¬ v 153 ∨ v 189 ∨ v 80 ∨ v 154 ∨ ¬ v 59 ∨ ¬ v 27 ∨ v 74 ∨ v 156 ∨ v 63 ∨ v 101 ∨ ¬ v 14 ∨ v 76 ∨ v 151 ∨ v 115 ∨ v 25 ∨ ¬ v 70 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b2 : v 2 := u5x0 h.g34.c4429 b34 (neg2 b158) b189 b225
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b150 : v 150 := u4x2 (d16319 v h) (neg2 b153) b152 b151
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b78 : ¬ v 78 := u3x1 h.g25.c3437 (neg2 b150) b25
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  exact u9x9 (d16727 v h) b13 (neg2 b60) (neg2 b2) b80 (neg2 b59) (neg2 b27) b74 b101 b76

theorem d16738 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 80 ∨ v 76 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : ¬ v 6 := u10x0 (d16723 v h) b76 (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b41 : ¬ v 41 := u7x0 (d16729 v h) b74 (neg2 b14) b76 (neg2 b57) b73 (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b59 : v 59 := u5x0 h.g21.c2905 b73 b74 b63 b76
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b25 : ¬ v 25 := u9x0 (d16672 v h) (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b153 : v 153 := u14x0 (d16736 v h) b189 b80 b6 b76 b25 (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b118
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u19x0 (d16737 v h) (neg2 b158) (neg2 b153) b189 b80 b154 (neg2 b59) (neg2 b27) b74 b156 b63 b101 (neg2 b14) b76 b151 b115 b25 (neg2 b70) b33
  have b60 : ¬ v 60 := u12x0 (d16735 v h) (neg2 b34) b80 (neg2 b27) b6 b76 b77 (neg2 b57) b18 b17 (neg2 b70) (neg2 b3)
  have b78 : v 78 := u5x2 h.g21.c2986 b60 b77 b63 b80
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b150 : ¬ v 150 := u3x0 h.g25.c3437 (neg2 b78) b25
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b152 : v 152 := u4x1 (d16319 v h) (neg2 b153) b150 b151
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  exact u2x2 h.g25.c3449 (neg2 b152) b88

theorem d16739 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 76 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : ¬ v 6 := u10x0 (d16723 v h) b76 (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b41 : ¬ v 41 := u7x0 (d16729 v h) b74 (neg2 b14) b76 (neg2 b57) b73 (neg2 b3)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b59 : v 59 := u5x0 h.g21.c2905 b73 b74 b63 b76
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b25 : ¬ v 25 := u9x0 (d16672 v h) (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b189 : v 189 := u11x0 (d16738 v h) b80 b76 (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b235 : v 235 := u5x4 h.g34.c4278 b17 b33 b41 (neg2 b189)
  have b28 : v 28 := u6x2 (d16717 v h) (neg2 b189) b41 b25 b17 (neg2 b79)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u5x1 (d10668 v h) b267 b265 b269 b271
  have b60 : ¬ v 60 := u4x3 h.g7.c602 (neg2 b27) (neg2 b28) (neg2 b59)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b19 : ¬ v 19 := u4x0 h.g4.c378 (neg2 b20) (neg2 b27) (neg2 b28)
  have b78 : v 78 := u5x2 h.g21.c2986 b60 b77 b63 b80
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b5 : v 5 := u6x2 (d10590 v h) b19 (neg2 b189) (neg2 b163) b17 (neg2 b235)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d16740 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : ¬ v 25 := u9x0 (d16672 v h) (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u10x0 (d16723 v h) b76 (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b41 : ¬ v 41 := u7x0 (d16729 v h) b74 (neg2 b14) b76 (neg2 b57) b73 (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b80 : v 80 := u10x0 (d16739 v h) b76 (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b114 : v 114 := u3x1 (d16324 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b155 : ¬ v 155 := u5x0 (d16668 v h) (neg2 b114) b101 (neg2 b70) (neg2 b3)
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b186 : ¬ v 186 := u3x0 h.g28.c3670 (neg2 b82) b33
  have b150 : ¬ v 150 := u3x0 h.g25.c3438 (neg2 b82) b33
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b189 : ¬ v 189 := u4x0 (d16337 v h) b188 b186 b187
  have b153 : ¬ v 153 := u4x0 (d16319 v h) b152 b150 b151
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b4 : v 4 := u7x0 (d15391 v h) (neg2 b80) (neg2 b70) b118 (neg2 b79) b26 b154
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b2 : ¬ v 2 := u6x1 (d16665 v h) (neg2 b14) (neg2 b4) b153 b189 (neg2 b34)
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d16741 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 63 ∨ ¬ v 8 ∨ v 14 ∨ v 59 ∨ ¬ v 6 ∨ v 153 ∨ v 189 ∨ v 120 ∨ v 228 ∨ v 156 ∨ ¬ v 34 ∨ v 155 ∨ ¬ v 76 ∨ ¬ v 57 ∨ v 18 ∨ v 265 ∨ ¬ v 70 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b58 : ¬ v 58 := u6x0 (d16692 v h) (neg2 b34) (neg2 b63) b189 b153 (neg2 b2)
  have b4 : ¬ v 4 := u7x0 (d16690 v h) (neg2 b8) b189 b153 (neg2 b2) b59 (neg2 b6)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b154 : v 154 := u8x1 (d16659 v h) (neg2 b76) b156 b120 b155 b119 b18 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b93 : ¬ v 93 := u3x1 h.g25.c3465 (neg2 b154) b58
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b194 : ¬ v 194 := u4x1 (d15659 v h) b18 (neg2 b158) b265
  have b47 : ¬ v 47 := u4x1 h.g8.c734 (neg2 b41) (neg2 b57) (neg2 b63)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g43.c5847 b14 b122 b47 b194 b230

theorem d16742 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 156 ∨ v 155 ∨ v 157 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d12718 v h) b261 b158

theorem d16743 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 80 ∨ ¬ v 6 ∨ v 153 ∨ v 189 ∨ v 120 ∨ v 228 ∨ v 156 ∨ ¬ v 34 ∨ v 155 ∨ v 78 ∨ ¬ v 76 ∨ v 77 ∨ ¬ v 57 ∨ v 18 ∨ v 265 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b2 : v 2 := u4x0 (d16742 v h) b156 b155 b157
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b63 : ¬ v 63 := u19x1 (d16741 v h) (neg2 b2) (neg2 b8) b14 b59 (neg2 b6) b153 b189 b120 b228 b156 (neg2 b34) b155 (neg2 b76) (neg2 b57) b18 b265 (neg2 b70) b118
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d16744 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 6 ∨ v 153 ∨ v 189 ∨ v 120 ∨ v 228 ∨ v 156 ∨ ¬ v 34 ∨ v 155 ∨ v 78 ∨ ¬ v 76 ∨ v 77 ∨ ¬ v 57 ∨ v 18 ∨ v 265 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b2 : v 2 := u4x0 (d16742 v h) b156 b155 b157
  have b14 : v 14 := u19x0 (d16743 v h) b80 (neg2 b6) b153 b189 b120 b228 b156 (neg2 b34) b155 b78 (neg2 b76) b77 (neg2 b57) b18 b265 (neg2 b70) (neg2 b3) b118
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b4 : ¬ v 4 := u6x2 (d16665 v h) (neg2 b14) (neg2 b2) b153 b189 (neg2 b34)
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b8 : ¬ v 8 := u4x1 h.g4.c339 (neg2 b3) (neg2 b57) (neg2 b60)
  have b154 : v 154 := u8x1 (d16659 v h) (neg2 b76) b156 b120 b155 b119 b18 b118
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b44 : ¬ v 44 := u4x1 h.g8.c731 (neg2 b41) (neg2 b57) (neg2 b60)
  exact u7x7 (d15077 v h) b78 b44 b80 b77 b8 (neg2 b3) (neg2 b41)

theorem d16745 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 14 ∨ v 26 ∨ ¬ v 29 ∨ ¬ v 80 ∨ ¬ v 2 ∨ v 153 ∨ v 189 ∨ ¬ v 21 ∨ ¬ v 34 ∨ v 78 ∨ ¬ v 76 ∨ v 77 ∨ ¬ v 57 ∨ v 18 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b16 : v 16 := u5x4 h.g11.c1209 b8 b77 (neg2 b70) b14
  have b72 : ¬ v 72 := u5x4 h.g11.c1199 b8 b77 b78 b14
  have b154 : v 154 := u13x2 (d16721 v h) (neg2 b2) (neg2 b16) (neg2 b34) b153 b189 (neg2 b29) (neg2 b80) (neg2 b57) (neg2 b79) (neg2 b70) (neg2 b3) b118
  have b4 : ¬ v 4 := u8x2 (d16666 v h) (neg2 b16) (neg2 b2) b153 b189 (neg2 b34) (neg2 b57) (neg2 b3)
  have b69 : ¬ v 69 := u3x1 h.g25.c3460 (neg2 b154) b4
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  exact u4x4 h.g4.c387 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d16746 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 26 ∨ ¬ v 29 ∨ ¬ v 80 ∨ ¬ v 21 ∨ ¬ v 76 ∨ v 18 ∨ ¬ v 79 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  exact u4x4 h.g4.c387 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d16747 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 69 ∨ v 26 ∨ ¬ v 80 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b154 : v 154 := u7x6 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 (neg2 b79) b26
  exact u3x3 h.g25.c3460 (neg2 b154) (neg2 b69) b4

theorem d16748 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 153 ∨ v 189 ∨ ¬ v 21 ∨ v 120 ∨ v 228 ∨ v 156 ∨ ¬ v 34 ∨ ¬ v 27 ∨ v 155 ∨ v 78 ∨ v 66 ∨ ¬ v 76 ∨ v 25 ∨ ¬ v 57 ∨ v 18 ∨ v 265 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b2 : v 2 := u4x0 (d16742 v h) b156 b155 b157
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b80 : v 80 := u18x0 (d16744 v h) (neg2 b6) b153 b189 b120 b228 b156 (neg2 b34) b155 b78 (neg2 b76) b77 (neg2 b57) b18 b265 (neg2 b70) (neg2 b3) b118
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b69 : v 69 := u9x0 (d16746 v h) b26 (neg2 b29) (neg2 b80) (neg2 b21) (neg2 b76) b18 (neg2 b79) b71
  have b4 : v 4 := u7x0 (d16747 v h) (neg2 b69) b26 (neg2 b80) (neg2 b79) (neg2 b70) b118
  have b14 : ¬ v 14 := u6x0 (d16665 v h) (neg2 b2) (neg2 b4) b153 b189 (neg2 b34)
  have b8 : ¬ v 8 := u7x1 (d16690 v h) (neg2 b4) b189 b153 (neg2 b2) b59 (neg2 b6)
  exact u20x20 (d16745 v h) b8 b14 b26 (neg2 b29) (neg2 b80) (neg2 b2) b153 b189 (neg2 b21) (neg2 b34) b78 (neg2 b76) b77 (neg2 b57) b18 (neg2 b79) (neg2 b70) b71 (neg2 b3) b118

theorem d16749 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 43 ∨ v 80 ∨ ¬ v 85 ∨ v 6 ∨ v 78 ∨ v 74 ∨ v 77 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 70 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b16 : v 16 := u5x4 h.g10.c1119 b6 b73 b74 b14
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b47 : v 47 := u5x3 h.g18.c2284 b43 (neg2 b85) b74 b48
  have b63 : v 63 := u5x3 h.g21.c2986 b60 b77 b78 b80
  exact u4x4 h.g8.c734 (neg2 b41) (neg2 b47) (neg2 b57) (neg2 b63)

theorem d16750 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 80 ∨ ¬ v 85 ∨ v 78 ∨ v 77 ∨ ¬ v 57 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  have b44 : v 44 := u5x0 h.g18.c2363 (neg2 b85) b78 b47 b80
  exact u4x4 h.g8.c731 (neg2 b41) (neg2 b44) (neg2 b57) (neg2 b60)

theorem d16751 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 85 ∨ v 6 ∨ v 78 ∨ v 74 ∨ v 77 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 70 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b14 : ¬ v 14 := u7x0 (d16750 v h) b80 (neg2 b85) b78 b77 (neg2 b57) (neg2 b3)
  have b16 : v 16 := u5x4 h.g10.c1119 b6 b73 b74 b14
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b43 : v 43 := u12x1 (d16749 v h) b14 b80 (neg2 b85) b6 b78 b74 b77 (neg2 b57) b73 (neg2 b70) (neg2 b3)
  have b64 : ¬ v 64 := u4x3 h.g4.c343 (neg2 b3) (neg2 b16) (neg2 b57)
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b59 : ¬ v 59 := u4x3 h.g8.c730 (neg2 b41) (neg2 b43) (neg2 b57)
  have b63 : v 63 := u5x3 h.g21.c2907 b59 b73 b74 b64
  have b47 : v 47 := u5x3 h.g18.c2365 b44 (neg2 b85) b78 b48
  exact u4x4 h.g8.c734 (neg2 b41) (neg2 b47) (neg2 b57) (neg2 b63)

theorem d16752 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b25 : ¬ v 25 := u9x0 (d16672 v h) (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b76 : v 76 := u9x0 (d16740 v h) (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b74 : ¬ v 74 := u4x3 (d16438 v h) (neg2 b76) b115 b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b114 : v 114 := u3x1 (d16324 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  have b155 : ¬ v 155 := u5x0 (d16668 v h) (neg2 b114) b101 (neg2 b70) (neg2 b3)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b186 : ¬ v 186 := u3x0 h.g28.c3670 (neg2 b82) b33
  have b150 : ¬ v 150 := u3x0 h.g25.c3438 (neg2 b82) b33
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b189 : ¬ v 189 := u4x0 (d16337 v h) b188 b186 b187
  have b153 : ¬ v 153 := u4x0 (d16319 v h) b152 b150 b151
  have b6 : ¬ v 6 := u22x0 (d16748 v h) b153 b189 (neg2 b21) b120 b228 b156 (neg2 b34) (neg2 b27) b155 b78 b66 (neg2 b76) b25 (neg2 b57) b18 b265 (neg2 b79) (neg2 b70) b71 (neg2 b3) b118
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b154 : v 154 := u13x1 (d16667 v h) b155 b153 b189 (neg2 b34) (neg2 b76) b6 (neg2 b57) b18 b73 (neg2 b70) (neg2 b3) b118
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b80 : v 80 := u10x0 (d16751 v h) (neg2 b85) b6 b78 b74 b77 (neg2 b57) b73 (neg2 b70) (neg2 b3)
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b69 : v 69 := u9x0 (d16746 v h) b26 (neg2 b29) (neg2 b80) (neg2 b21) (neg2 b76) b18 (neg2 b79) b71
  exact u11x11 (d15700 v h) (neg2 b75) b124 b196 b160 b126 b162 b234 b198 (neg2 b69) b19 b6

theorem d16753 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 88 ∨ v 75 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  exact u5x5 h.g18.c2268 b43 b73 b46 b75 (neg2 b88)

theorem d16754 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 21 ∨ ¬ v 8 ∨ ¬ v 59 ∨ v 156 ∨ ¬ v 26 ∨ v 154 ∨ v 155 ∨ ¬ v 74 ∨ ¬ v 30 ∨ v 78 ∨ v 161 ∨ ¬ v 77 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b25 : v 25 := u2x1 (d7927 v h) (neg2 b77)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b5 : v 5 := u7x6 (d15558 v h) b76 b75 (neg2 b26) (neg2 b77) (neg2 b2) b27
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  have b61 : v 61 := u5x1 h.g21.c3040 b60 b78 b63 b80
  have b19 : ¬ v 19 := u4x0 h.g5.c491 (neg2 b21) (neg2 b59) (neg2 b61)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b41 : ¬ v 41 := u8x0 (d16753 v h) (neg2 b88) b75 (neg2 b30) (neg2 b25) (neg2 b6) b73 (neg2 b3)
  have b49 : v 49 := u4x2 (d8019 v h) b41 b57 b17
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d16755 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 59 ∨ v 156 ∨ ¬ v 77 ∨ ¬ v 2 ∨ v 34 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : v 25 := u2x1 (d7927 v h) (neg2 b77)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b74 : v 74 := u5x2 h.g14.c1683 b27 b73 (neg2 b79) b76
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b78 : ¬ v 78 := u5x2 h.g15.c1719 b27 (neg2 b77) (neg2 b79) b76
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b8 : v 8 := u5x0 h.g11.c1243 (neg2 b69) b12 b14 b80
  have b72 : ¬ v 72 := u8x0 (d11678 v h) (neg2 b69) b250 b142 b214 b178 b14 b249
  have b21 : v 21 := u5x1 h.g12.c1418 b18 (neg2 b74) b71 b72
  have b75 : v 75 := u20x0 (d16754 v h) (neg2 b21) (neg2 b8) (neg2 b59) b156 (neg2 b26) b154 b155 (neg2 b74) (neg2 b30) b78 b161 (neg2 b77) (neg2 b2) b80 (neg2 b6) b76 b57 b17 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u5x1 h.g43.c5829 b14 b158 b194 b230
  have b144 : ¬ v 144 := u5x1 h.g43.c5856 b14 b158 b194 b230
  have b344 : ¬ v 344 := u2x0 h.g52.c7116 b252
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b343 : v 343 := u5x3 h.g52.c7124 (neg2 b79) b341 b342 b344
  have b199 : ¬ v 199 := u3x1 h.g52.c7111 (neg2 b343) b27
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b42 : v 42 := u5x2 h.g35.c4492 b18 (neg2 b122) b199 b235
  exact u4x4 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41) (neg2 b42)

theorem d16756 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 75 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 6 ∨ v 76 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d16757 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : ¬ v 49 := u8x0 (d16756 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b73 (neg2 b3)
  have b41 : v 41 := u4x0 (d8019 v h) b57 b49 b17
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  exact u5x5 h.g18.c2267 b43 b73 b46 b75 b76

theorem d16758 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 6 ∨ v 76 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d16759 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b41 : ¬ v 41 := u8x0 (d16758 v h) (neg2 b14) (neg2 b30) (neg2 b25) (neg2 b6) b76 b73 (neg2 b3)
  have b49 : v 49 := u4x2 (d8019 v h) b41 b57 b17
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  exact u5x5 h.g19.c2598 b51 b73 b54 b55 b76

theorem d16760 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ ¬ v 77 ∨ ¬ v 2 ∨ v 34 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b25 : v 25 := u2x1 (d7927 v h) (neg2 b77)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b14 : ¬ v 14 := u8x0 (d16759 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b74 : v 74 := u5x2 h.g14.c1683 b27 b73 (neg2 b79) b76
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b75 : v 75 := u8x0 (d16757 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u5x1 h.g41.c5504 b12 b158 b194 b230
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b59 : ¬ v 59 := u16x1 (d16755 v h) b14 b156 (neg2 b77) (neg2 b2) b34 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3)
  have b199 : ¬ v 199 := u7x1 (d9241 v h) (neg2 b163) b382 b354 b326 b93 b59
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b42 : v 42 := u5x2 h.g35.c4492 b18 (neg2 b122) b199 b235
  exact u4x4 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41) (neg2 b42)

theorem d16761 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 2 ∨ v 34 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : v 25 := u2x1 (d7927 v h) (neg2 b77)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b75 : v 75 := u8x0 (d16757 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b156 : v 156 := u14x0 (d16760 v h) (neg2 b77) (neg2 b2) b34 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3)
  exact u3x3 h.g25.c3477 (neg2 b156) (neg2 b75) b18

theorem d16762 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 77 ∨ v 34 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b74 : v 74 := u5x2 h.g14.c1683 b27 b73 (neg2 b79) b76
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b75 : v 75 := u8x0 (d16757 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b14 : ¬ v 14 := u8x0 (d16759 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b8 : v 8 := u5x0 h.g11.c1216 b77 b12 b14 b80
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b344 : ¬ v 344 := u2x0 h.g52.c7116 b252
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b144 : ¬ v 144 := u3x1 h.g45.c6436 (neg2 b261) b14
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b343 : v 343 := u5x3 h.g52.c7124 (neg2 b79) b341 b342 b344
  have b199 : ¬ v 199 := u3x1 h.g52.c7111 (neg2 b343) b27
  have b204 : ¬ v 204 := u3x1 h.g52.c7112 (neg2 b343) b28
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b42 : v 42 := u5x2 h.g35.c4492 b18 (neg2 b122) b199 b235
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b26 : ¬ v 26 := u4x1 h.g6.c533 (neg2 b25) (neg2 b41) (neg2 b42)
  have b269 : v 269 := u5x2 (d12977 v h) b267 b271 b265 b27
  exact u3x3 h.g45.c6498 (neg2 b269) (neg2 b122) b26

theorem d16763 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 310 ∨ v 344 ∨ v 28 ∨ v 272 ∨ v 247 ∨ ¬ v 74 ∨ v 25 ∨ v 245 ∨ v 309 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b343 : ¬ v 343 := u3x0 h.g52.c7114 (neg2 b212) b30
  have b271 : ¬ v 271 := u3x0 h.g46.c6517 (neg2 b212) b30
  have b342 : v 342 := u5x2 h.g52.c7124 (neg2 b79) b341 b343 b344
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : ¬ v 168 := u3x1 h.g52.c7104 (neg2 b342) b28
  exact u2x2 h.g45.c6504 (neg2 b270) b168

theorem d16764 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 60 ∨ ¬ v 59 ∨ v 344 ∨ ¬ v 21 ∨ v 28 ∨ v 72 ∨ ¬ v 163 ∨ v 272 ∨ v 247 ∨ ¬ v 74 ∨ ¬ v 27 ∨ v 25 ∨ v 77 ∨ ¬ v 2 ∨ v 153 ∨ v 189 ∨ v 80 ∨ v 245 ∨ v 309 ∨ ¬ v 79 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b30 : v 30 := u11x0 (d16763 v h) b310 b344 b28 b272 b247 (neg2 b74) b25 b245 b309 (neg2 b79)
  have b62 : ¬ v 62 := u4x3 h.g7.c604 (neg2 b27) (neg2 b30) (neg2 b59)
  have b63 : v 63 := u5x3 h.g21.c3004 b60 b77 b62 b80
  have b58 : v 58 := u5x0 h.g21.c2890 b61 b62 b71 b72
  have b5 : ¬ v 5 := u4x1 h.g2.c176 (neg2 b2) (neg2 b58) (neg2 b59)
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b35 : v 35 := u5x1 h.g36.c4673 b5 (neg2 b163) b189 b225
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  exact u4x4 h.g8.c689 (neg2 b35) (neg2 b39) (neg2 b59) (neg2 b63)

theorem d16765 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 344 ∨ ¬ v 21 ∨ v 72 ∨ ¬ v 8 ∨ ¬ v 163 ∨ v 272 ∨ v 247 ∨ v 68 ∨ ¬ v 106 ∨ ¬ v 74 ∨ ¬ v 27 ∨ v 25 ∨ v 77 ∨ ¬ v 2 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 245 ∨ v 309 ∨ ¬ v 79 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b29 : ¬ v 29 := u22x0 (d16764 v h) b60 (neg2 b59) b344 (neg2 b21) b28 b72 (neg2 b163) b272 b247 (neg2 b74) (neg2 b27) b25 b77 (neg2 b2) b153 b189 b80 b245 b309 (neg2 b79) b71
  have b78 : ¬ v 78 := u5x2 h.g14.c1584 b25 b29 (neg2 b79) b68
  have b66 : v 66 := u5x2 h.g13.c1575 b25 b29 (neg2 b79) b68
  have b63 : v 63 := u5x3 h.g21.c2986 b60 b77 b78 b80
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b13 : ¬ v 13 := u4x1 h.g2.c185 (neg2 b5) (neg2 b59) (neg2 b63)
  exact u4x4 (d7904 v h) b80 b13 b78 b7

theorem d16766 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 163 ∨ v 272 ∨ v 75 ∨ ¬ v 27 ∨ v 34 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b77 : ¬ v 77 := u13x0 (d16761 v h) (neg2 b2) b34 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3)
  have b25 : ¬ v 25 := u12x0 (d16762 v h) b77 b34 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : v 74 := u4x1 h.g12.c1273 b73 b75 b76
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b72 : ¬ v 72 := u8x0 (d11678 v h) (neg2 b69) b250 b142 b214 b178 b14 b249
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b21 : v 21 := u5x1 h.g12.c1418 b18 (neg2 b74) b71 b72
  have b344 : ¬ v 344 := u2x0 h.g52.c7116 b252
  have b59 : ¬ v 59 := u23x0 (d16765 v h) b344 (neg2 b21) b72 (neg2 b8) (neg2 b163) b272 b247 b68 (neg2 b106) (neg2 b74) (neg2 b27) b25 b77 (neg2 b2) b153 b189 b80 (neg2 b6) b245 b309 (neg2 b79) b71
  have b199 : ¬ v 199 := u7x1 (d9241 v h) (neg2 b163) b382 b354 b326 b93 b59
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b41 : v 41 := u5x2 h.g34.c4277 b17 b33 b199 b57
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b49 : v 49 := u6x0 (d16366 v h) (neg2 b95) b355 b214 b57 b114
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d16767 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 47 ∨ v 63 ∨ ¬ v 59 ∨ v 31 ∨ ¬ v 14 ∨ ¬ v 261 ∨ ¬ v 69 ∨ ¬ v 116 ∨ ¬ v 27 ∨ v 25 ∨ v 57 ∨ ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b204 : v 204 := u5x3 h.g43.c6011 b31 b132 b47 b63
  have b55 : v 55 := u5x3 h.g43.c6017 b31 b132 b47 b63
  have b49 : ¬ v 49 := u4x2 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b55)
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b203 : ¬ v 203 := u2x0 h.g29.c3780 b92
  have b28 : ¬ v 28 := u4x1 h.g7.c602 (neg2 b27) (neg2 b59) (neg2 b60)
  have b202 : v 202 := u5x3 h.g29.c3788 (neg2 b204) b200 b201 b203
  exact u3x3 h.g29.c3776 (neg2 b202) (neg2 b79) b28

theorem d16768 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 63 ∨ ¬ v 59 ∨ v 96 ∨ v 68 ∨ ¬ v 106 ∨ ¬ v 27 ∨ v 25 ∨ v 77 ∨ v 80 ∨ ¬ v 6 ∨ v 57 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b78 : v 78 := u5x2 h.g21.c2986 b60 b77 b63 b80
  have b94 : ¬ v 94 := u5x2 h.g21.c2995 b60 b77 b63 b80
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b111 : ¬ v 111 := u3x0 h.g22.c3183 (neg2 b95) b60
  have b66 : v 66 := u5x2 h.g20.c2794 b57 b61 (neg2 b95) b68
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b7 : v 7 := u3x2 h.g22.c3169 (neg2 b110) (neg2 b66)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d16769 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 14 ∨ ¬ v 261 ∨ ¬ v 69 ∨ v 68 ∨ ¬ v 116 ∨ ¬ v 106 ∨ ¬ v 27 ∨ v 25 ∨ v 77 ∨ v 80 ∨ ¬ v 6 ∨ v 57 ∨ ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b31 : ¬ v 31 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b27)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b63 : ¬ v 63 := u4x3 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b59)
  have b8 : ¬ v 8 := u13x0 (d16768 v h) b63 (neg2 b59) b96 b68 (neg2 b106) (neg2 b27) b25 b77 b80 (neg2 b6) b57 (neg2 b79)
  have b165 : ¬ v 165 := u3x0 h.g26.c3534 (neg2 b70) b8
  have b164 : ¬ v 164 := u3x0 h.g26.c3526 (neg2 b69) b8
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b47 : v 47 := u15x1 (d16767 v h) b8 b63 (neg2 b59) b31 (neg2 b14) (neg2 b261) (neg2 b69) (neg2 b116) (neg2 b27) b25 b57 (neg2 b79) (neg2 b70) (neg2 b3)
  have b41 : ¬ v 41 := u4x2 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b47)
  have b49 : v 49 := u4x3 (d8046 v h) b25 b57 b41
  have b204 : v 204 := u4x0 (d8040 v h) b25 b41 b57
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b168 : v 168 := u5x2 h.g43.c5999 b31 b132 b55 b63
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b166 : v 166 := u5x3 h.g26.c3556 (neg2 b168) b164 b165 b167
  have b28 : ¬ v 28 := u4x1 h.g7.c602 (neg2 b27) (neg2 b59) (neg2 b60)
  exact u3x3 h.g26.c3544 (neg2 b166) (neg2 b79) b28

theorem d16770 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 156 ∨ ¬ v 27 ∨ v 34 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b77 : ¬ v 77 := u13x0 (d16761 v h) (neg2 b2) b34 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3)
  have b25 : ¬ v 25 := u12x0 (d16762 v h) b77 b34 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : v 74 := u4x1 h.g12.c1273 b73 b75 b76
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b14 : v 14 := u18x0 (d16766 v h) (neg2 b163) b272 b75 (neg2 b27) b34 b153 b189 b80 (neg2 b6) b76 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b59 : ¬ v 59 := u16x0 (d16769 v h) (neg2 b14) (neg2 b261) (neg2 b69) b68 (neg2 b116) (neg2 b106) (neg2 b27) b25 b77 b80 (neg2 b6) b57 (neg2 b79) (neg2 b70) (neg2 b3)
  have b199 : ¬ v 199 := u7x1 (d9241 v h) (neg2 b163) b382 b354 b326 b93 b59
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b4 : ¬ v 4 := u9x0 (d16699 v h) b189 b153 (neg2 b69) (neg2 b2) b80 b59 (neg2 b6) (neg2 b70)
  have b26 : ¬ v 26 := u10x0 (d16673 v h) (neg2 b27) b189 b153 (neg2 b2) b68 (neg2 b106) b59 b25 (neg2 b79)
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b41 : v 41 := u5x2 h.g34.c4277 b17 b33 b199 b57
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b21 : v 21 := u5x1 h.g12.c1418 b18 (neg2 b74) b71 b72
  have b29 : ¬ v 29 := u14x0 (d16676 v h) (neg2 b21) b194 b230 b158 (neg2 b27) b189 b153 (neg2 b69) b12 (neg2 b74) b80 (neg2 b6) b77
  have b78 : ¬ v 78 := u5x2 h.g14.c1584 b25 b29 (neg2 b79) b68
  have b60 : v 60 := u5x0 h.g21.c2983 b77 b78 (neg2 b95) b80
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  exact u4x4 h.g8.c748 (neg2 b44) (neg2 b46) (neg2 b60) (neg2 b62)

theorem d16771 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 59 ∨ ¬ v 8 ∨ v 142 ∨ v 178 ∨ v 250 ∨ v 214 ∨ v 14 ∨ v 156 ∨ ¬ v 27 ∨ v 25 ∨ v 77 ∨ v 34 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ v 71 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b72 : ¬ v 72 := u8x0 (d11678 v h) (neg2 b69) b250 b142 b214 b178 b14 b249
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b21 : v 21 := u5x1 h.g12.c1418 b18 (neg2 b74) b71 b72
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b344 : ¬ v 344 := u2x0 h.g52.c7116 b252
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : ¬ v 163 := u23x5 (d16765 v h) (neg2 b59) b344 (neg2 b21) b72 (neg2 b8) b272 b247 b68 (neg2 b106) (neg2 b74) (neg2 b27) b25 b77 (neg2 b2) b153 b189 b80 (neg2 b6) b245 b309 (neg2 b79) b71
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d16772 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ v 101 ∨ v 60 ∨ ¬ v 59 ∨ ¬ v 27 ∨ v 77 ∨ ¬ v 2 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d16774 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 35 ∨ v 67 ∨ v 68 ∨ ¬ v 59 ∨ ¬ v 27 ∨ v 25 ∨ v 57 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : ¬ v 62 := u4x3 h.g8.c688 (neg2 b35) (neg2 b38) (neg2 b59)
  have b30 : ¬ v 30 := u4x1 h.g6.c520 (neg2 b27) (neg2 b35) (neg2 b38)
  have b61 : v 61 := u5x1 h.g20.c2809 b57 b62 b67 b68
  have b29 : v 29 := u5x1 h.g14.c1593 b25 b30 (neg2 b79) b68
  exact u4x4 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59) (neg2 b61)

theorem d16775 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 8 ∨ v 142 ∨ v 178 ∨ v 250 ∨ v 214 ∨ v 14 ∨ v 156 ∨ ¬ v 27 ∨ v 25 ∨ v 77 ∨ v 34 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ v 71 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b101 : ¬ v 101 := u23x0 (d16771 v h) (neg2 b59) (neg2 b8) b142 b178 b250 b214 b14 b156 (neg2 b27) b25 b77 b34 b153 b189 b80 (neg2 b6) b57 b18 b17 (neg2 b79) b71 (neg2 b3)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b13 : v 13 := u9x0 (d16705 v h) (neg2 b2) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b5 : ¬ v 5 := u9x0 (d16772 v h) (neg2 b13) b101 b60 (neg2 b59) (neg2 b27) b77 (neg2 b2) b80
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b38 : ¬ v 38 := u9x0 (d16774 v h) (neg2 b35) b67 b68 (neg2 b59) (neg2 b27) b25 b57 (neg2 b79)
  have b37 : v 37 := u5x1 h.g16.c1916 b34 b38 b71 (neg2 b84)
  have b39 : v 39 := u5x3 h.g17.c2029 b36 b77 b38 b80
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  have b61 : ¬ v 61 := u4x3 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59)
  have b63 : ¬ v 63 := u4x3 h.g8.c689 (neg2 b35) (neg2 b39) (neg2 b59)
  have b78 : ¬ v 78 := u5x2 h.g14.c1584 b25 b29 (neg2 b79) b68
  exact u5x5 h.g21.c3040 b60 b61 b78 b63 b80

theorem d16776 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 155 ∨ v 227 ∨ v 191 ∨ v 4 ∨ ¬ v 8 ∨ v 142 ∨ v 178 ∨ v 250 ∨ v 214 ∨ v 14 ∨ ¬ v 75 ∨ v 156 ∨ ¬ v 27 ∨ v 25 ∨ v 77 ∨ v 34 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 226 ∨ v 249 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ v 71 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b72 : ¬ v 72 := u8x0 (d11678 v h) (neg2 b69) b250 b142 b214 b178 b14 b249
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b21 : v 21 := u5x1 h.g12.c1418 b18 (neg2 b74) b71 b72
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b10 : ¬ v 10 := u4x1 h.g2.c215 (neg2 b8) (neg2 b20) (neg2 b21)
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b35 : v 35 := u5x1 h.g36.c4673 b5 (neg2 b163) b189 b225
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  exact u5x5 h.g13.c1575 b25 b29 b66 (neg2 b79) b68

theorem d16777 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 75 ∨ v 156 ∨ ¬ v 27 ∨ v 34 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b77 : ¬ v 77 := u13x0 (d16761 v h) (neg2 b2) b34 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3)
  have b25 : ¬ v 25 := u12x0 (d16762 v h) b77 b34 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b59 : ¬ v 59 := u23x0 (d16775 v h) (neg2 b8) b142 b178 b250 b214 b14 b156 (neg2 b27) b25 b77 b34 b153 b189 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) b71 (neg2 b3)
  have b4 : ¬ v 4 := u7x2 (d16715 v h) b153 b34 b189 (neg2 b8) b59 (neg2 b6)
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b101 : ¬ v 101 := u28x0 (d16776 v h) b155 b227 b191 b4 (neg2 b8) b142 b178 b250 b214 b14 (neg2 b75) b156 (neg2 b27) b25 b77 b34 b153 b189 b80 (neg2 b6) b226 b249 b18 b17 (neg2 b79) b71 (neg2 b3)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b62 : v 62 := u20x3 (d16710 v h) b153 b189 b155 b14 (neg2 b27) b74 b120 b156 b80 b59 (neg2 b6) b76 b115 b77 b18 b73 (neg2 b70) b71 b118
  exact u14x14 (d16719 v h) b153 (neg2 b62) b189 (neg2 b8) b101 (neg2 b63) b14 b74 b80 (neg2 b6) b76 b25 b73 (neg2 b79)

theorem d16778 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 59 ∨ ¬ v 14 ∨ v 156 ∨ ¬ v 27 ∨ v 25 ∨ v 77 ∨ v 34 ∨ v 80 ∨ ¬ v 6 ∨ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b261 : ¬ v 261 := u16x2 (d16769 v h) (neg2 b59) (neg2 b14) (neg2 b69) b68 (neg2 b116) (neg2 b106) (neg2 b27) b25 b77 b80 (neg2 b6) b57 (neg2 b79) (neg2 b70) (neg2 b3)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b158 : v 158 := u2x1 (d12718 v h) b261
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d16779 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 74 ∨ ¬ v 14 ∨ ¬ v 6 ∨ v 76 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  exact u5x5 h.g19.c2580 b51 b73 b74 b55 b76

theorem d16780 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 14 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : ¬ v 49 := u7x0 (d16779 v h) b74 (neg2 b14) (neg2 b6) b76 b73 (neg2 b3)
  have b41 : v 41 := u4x0 (d8019 v h) b57 b49 b17
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  exact u5x5 h.g18.c2255 b43 b73 b74 b47 b76

theorem d16781 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ ¬ v 27 ∨ v 34 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b77 : ¬ v 77 := u13x0 (d16761 v h) (neg2 b2) b34 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3)
  have b25 : ¬ v 25 := u12x0 (d16762 v h) b77 b34 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b75 : v 75 := u16x0 (d16770 v h) b156 (neg2 b27) b34 b153 b189 b80 (neg2 b6) b76 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b14 : v 14 := u18x0 (d16777 v h) (neg2 b75) b156 (neg2 b27) b34 b153 b189 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b118
  have b74 : v 74 := u7x0 (d16780 v h) (neg2 b14) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b59 : ¬ v 59 := u16x1 (d16778 v h) (neg2 b101) (neg2 b14) b156 (neg2 b27) b25 b77 b34 b80 (neg2 b6) b57 b18 b17 (neg2 b79) (neg2 b70) (neg2 b3)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b4 : ¬ v 4 := u9x0 (d16699 v h) b189 b153 (neg2 b69) (neg2 b2) b80 b59 (neg2 b6) (neg2 b70)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b62 : v 62 := u5x2 h.g21.c2920 b59 b73 (neg2 b95) b76
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b199 : ¬ v 199 := u7x1 (d9241 v h) (neg2 b163) b382 b354 b326 b93 b59
  have b41 : v 41 := u5x2 h.g34.c4277 b17 b33 b199 b57
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b29 : ¬ v 29 := u14x0 (d16676 v h) (neg2 b21) b194 b230 b158 (neg2 b27) b189 b153 (neg2 b69) b12 (neg2 b74) b80 (neg2 b6) b77
  have b78 : ¬ v 78 := u5x2 h.g14.c1584 b25 b29 (neg2 b79) b68
  have b60 : v 60 := u5x0 h.g21.c2983 b77 b78 (neg2 b95) b80
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  exact u4x4 h.g8.c748 (neg2 b44) (neg2 b46) (neg2 b60) (neg2 b62)

theorem d16782 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 34 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b77 : ¬ v 77 := u13x0 (d16761 v h) (neg2 b2) b34 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3)
  have b25 : ¬ v 25 := u12x0 (d16762 v h) b77 b34 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b156 : v 156 := u15x0 (d16781 v h) (neg2 b27) b34 b153 b189 b80 (neg2 b6) b76 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b26 : v 26 := u3x2 h.g25.c3478 (neg2 b156) (neg2 b79)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b74 : v 74 := u4x1 h.g12.c1273 b73 b75 b76
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b29 : v 29 := u5x1 h.g14.c1593 b25 b30 (neg2 b79) b68
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d16783 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 41 ∨ ¬ v 204 ∨ ¬ v 59 ∨ v 78 ∨ v 25 ∨ v 77 ∨ v 80 ∨ ¬ v 6 ∨ v 57 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b168 : ¬ v 168 := u4x3 (d9126 v h) b60 b57 (neg2 b204)
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  have b49 : v 49 := u5x3 h.g34.c4346 b25 b33 b168 b57
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g8.c706 (neg2 b41) (neg2 b47) (neg2 b49)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

theorem d16784 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ ¬ v 59 ∨ v 235 ∨ ¬ v 69 ∨ ¬ v 30 ∨ v 78 ∨ v 27 ∨ v 25 ∨ v 77 ∨ ¬ v 2 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b41 : v 41 := u5x2 h.g34.c4277 b17 b33 b199 b57
  have b42 : v 42 := u5x2 h.g35.c4492 b18 (neg2 b122) b199 b235
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b8 : ¬ v 8 := u12x0 (d16783 v h) (neg2 b41) (neg2 b204) (neg2 b59) b78 b25 b77 b80 (neg2 b6) b57 (neg2 b3) b33
  have b14 : v 14 := u5x3 h.g11.c1234 b8 (neg2 b69) (neg2 b70) b80
  have b44 : v 44 := u7x1 (d15077 v h) b78 b80 b77 b8 (neg2 b3) (neg2 b41)
  have b63 : ¬ v 63 := u4x3 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b59)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b62 : ¬ v 62 := u4x3 h.g8.c748 (neg2 b44) (neg2 b46) (neg2 b60)
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b26 : ¬ v 26 := u4x0 h.g6.c543 (neg2 b30) (neg2 b42) (neg2 b46)
  have b38 : ¬ v 38 := u4x1 h.g7.c636 (neg2 b36) (neg2 b44) (neg2 b46)
  have b194 : v 194 := u5x3 h.g41.c5560 b12 b38 b158 b62
  exact u3x3 h.g45.c6514 (neg2 b271) (neg2 b194) b26

theorem d16785 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 235 ∨ v 157 ∨ v 154 ∨ v 155 ∨ ¬ v 30 ∨ ¬ v 2 ∨ v 34 ∨ v 76 ∨ v 18 ∨ v 73 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b50 : v 50 := u5x3 h.g35.c4516 b18 b34 (neg2 b158) b235
  have b26 : v 26 := u3x2 h.g25.c3478 (neg2 b156) (neg2 b79)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b54 : ¬ v 54 := u4x3 h.g6.c571 (neg2 b26) (neg2 b30) (neg2 b50)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b51 : v 51 := u5x0 h.g19.c2592 b73 b54 b75 b76
  have b5 : v 5 := u4x3 (d7889 v h) b75 b76 b11
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d16786 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b77 : ¬ v 77 := u13x0 (d16761 v h) (neg2 b2) b34 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3)
  have b25 : ¬ v 25 := u12x0 (d16762 v h) b77 b34 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) (neg2 b3)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b27 : ¬ v 27 := u14x0 (d16782 v h) b34 b153 b189 b80 (neg2 b6) b76 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b78 : ¬ v 78 := u5x2 h.g14.c1692 b27 b73 (neg2 b79) b76
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b74 : v 74 := u5x2 h.g14.c1683 b27 b73 (neg2 b79) b76
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b158 : ¬ v 158 := u12x0 (d16785 v h) b235 b157 b154 b155 (neg2 b30) (neg2 b2) b34 b76 b18 b73 (neg2 b79)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b59 : ¬ v 59 := u21x1 (d16784 v h) b158 b235 (neg2 b69) (neg2 b30) b78 b27 b25 b77 (neg2 b2) b153 b189 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b70) (neg2 b3) b33
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b62 : v 62 := u5x2 h.g21.c2920 b59 b73 (neg2 b95) b76
  have b60 : v 60 := u5x0 h.g21.c2983 b77 b78 (neg2 b95) b80
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b344 : ¬ v 344 := u2x0 h.g52.c7116 b252
  have b28 : ¬ v 28 := u4x0 h.g7.c608 (neg2 b30) (neg2 b60) (neg2 b62)
  have b343 : v 343 := u5x3 h.g52.c7124 (neg2 b79) b341 b342 b344
  exact u3x3 h.g52.c7112 (neg2 b343) (neg2 b204) b28

theorem d16787 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 61 ∨ ¬ v 63 ∨ v 72 ∨ ¬ v 2 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 34 ∨ v 153 ∨ v 189 ∨ ¬ v 6 ∨ v 76 ∨ v 73 ∨ v 71 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b45 : ¬ v 45 := u4x0 h.g8.c752 (neg2 b47) (neg2 b61) (neg2 b63)
  have b42 : v 42 := u5x0 h.g17.c2240 b45 b46 b71 b72
  have b39 : ¬ v 39 := u4x1 h.g7.c628 (neg2 b34) (neg2 b42) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c124 (neg2 b2) (neg2 b42) (neg2 b47)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d16788 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 160 ∨ ¬ v 116 ∨ v 156 ∨ v 155 ∨ v 161 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  exact u7x7 (d15213 v h) b88 b156 b155 b160 b161 b18 b85

theorem d16789 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 41 ∨ v 77 ∨ v 72 ∨ v 96 ∨ ¬ v 2 ∨ ¬ v 30 ∨ v 78 ∨ ¬ v 25 ∨ ¬ v 34 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 93 ∨ v 73 ∨ v 71 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b95 : ¬ v 95 := u3x1 h.g22.c3183 (neg2 b111) b60
  have b63 : v 63 := u5x3 h.g21.c2986 b60 b77 b78 b80
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b58 : ¬ v 58 := u6x0 (d16692 v h) (neg2 b34) (neg2 b63) b189 b153 (neg2 b2)
  have b61 : ¬ v 61 := u15x1 (d16787 v h) (neg2 b41) (neg2 b63) b72 (neg2 b2) (neg2 b30) (neg2 b25) (neg2 b34) b153 b189 (neg2 b6) b76 b73 b71 (neg2 b3)
  exact u5x5 h.g20.c2881 b58 b61 (neg2 b94) b71 b72

theorem d16790 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 34 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b78 : ¬ v 78 := u5x2 h.g14.c1692 b27 b73 (neg2 b79) b76
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b74 : v 74 := u5x2 h.g14.c1683 b27 b73 (neg2 b79) b76
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b75 : v 75 := u8x0 (d16757 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b14 : ¬ v 14 := u8x0 (d16759 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b26 : ¬ v 26 := u7x5 (d9148 v h) (neg2 b30) b189 (neg2 b34) b225 b153 (neg2 b2)
  have b8 : v 8 := u5x0 h.g11.c1243 (neg2 b69) b12 b14 b80
  have b72 : ¬ v 72 := u8x0 (d11678 v h) (neg2 b69) b250 b142 b214 b178 b14 b249
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b41 : v 41 := u7x0 (d16788 v h) b160 (neg2 b116) b156 b155 b161 b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b60 : v 60 := u19x0 (d16789 v h) (neg2 b41) b77 b72 b96 (neg2 b2) (neg2 b30) b78 (neg2 b25) (neg2 b34) b153 b189 b80 (neg2 b6) b76 b93 b73 b71 (neg2 b3)
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b61 : ¬ v 61 := u4x3 h.g6.c495 (neg2 b20) (neg2 b21) (neg2 b60)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b62 : v 62 := u5x2 h.g21.c2920 b59 b73 (neg2 b95) b76
  have b66 : v 66 := u5x2 h.g20.c2794 b57 b61 (neg2 b95) b68
  have b58 : ¬ v 58 := u6x0 (d16682 v h) (neg2 b34) b189 b153 (neg2 b2) (neg2 b62)
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b355 : ¬ v 355 := u4x0 (d8776 v h) b58 b59 b265
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b49 : v 49 := u6x0 (d16366 v h) (neg2 b95) b355 b214 b57 b114
  have b51 : v 51 := u5x3 h.g38.c4852 b27 b35 b43 b59
  exact u4x4 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49) (neg2 b51)

theorem d16791 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 58 ∨ v 60 ∨ v 72 ∨ ¬ v 8 ∨ v 96 ∨ v 68 ∨ ¬ v 106 ∨ v 109 ∨ v 112 ∨ ¬ v 6 ∨ v 57 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b94 : ¬ v 94 := u5x2 h.g20.c2881 b58 b61 b71 b72
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b111 : ¬ v 111 := u3x0 h.g22.c3183 (neg2 b95) b60
  have b66 : v 66 := u5x2 h.g20.c2794 b57 b61 (neg2 b95) b68
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b7 : v 7 := u3x2 h.g22.c3169 (neg2 b110) (neg2 b66)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d16792 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 96 ∨ v 68 ∨ ¬ v 106 ∨ ¬ v 69 ∨ ¬ v 2 ∨ ¬ v 59 ∨ ¬ v 27 ∨ v 25 ∨ ¬ v 34 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 57 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b72 : ¬ v 72 := u8x0 (d11678 v h) (neg2 b69) b250 b142 b214 b178 b14 b249
  have b63 : v 63 := u13x1 (d16768 v h) (neg2 b8) (neg2 b59) b96 b68 (neg2 b106) (neg2 b27) b25 b77 b80 (neg2 b6) b57 (neg2 b79)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b58 : ¬ v 58 := u6x0 (d16692 v h) (neg2 b34) (neg2 b63) b189 b153 (neg2 b2)
  have b61 : v 61 := u13x0 (d16791 v h) b58 b60 b72 (neg2 b8) b96 b68 (neg2 b106) b109 b112 (neg2 b6) b57 b71
  have b29 : ¬ v 29 := u4x1 h.g7.c603 (neg2 b27) (neg2 b59) (neg2 b61)
  have b78 : ¬ v 78 := u5x2 h.g14.c1584 b25 b29 (neg2 b79) b68
  have b66 : v 66 := u5x2 h.g13.c1575 b25 b29 (neg2 b79) b68
  have b95 : ¬ v 95 := u5x3 h.g21.c2983 b60 b77 b78 b80
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b13 : ¬ v 13 := u8x1 (d12271 v h) (neg2 b59) (neg2 b8) b80 b77 (neg2 b5) (neg2 b6) (neg2 b94)
  exact u4x4 (d7904 v h) b80 b13 b78 b7

theorem d16793 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 49 ∨ ¬ v 14 ∨ ¬ v 6 ∨ v 76 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b54 : v 54 := u5x2 h.g19.c2598 b51 b73 b55 b76
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  exact u4x4 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49) (neg2 b54)

theorem d16794 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 2 ∨ ¬ v 59 ∨ ¬ v 27 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b34 : v 34 := u13x0 (d16786 v h) b153 b189 b80 (neg2 b6) b76 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b25 : ¬ v 25 := u14x0 (d16790 v h) (neg2 b34) b153 b189 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b14 : v 14 := u18x0 (d16792 v h) b96 b68 (neg2 b106) (neg2 b69) (neg2 b2) (neg2 b59) (neg2 b27) b25 (neg2 b34) b153 b189 b80 (neg2 b6) b57 (neg2 b79) (neg2 b70) b71
  have b31 : ¬ v 31 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b27)
  have b4 : ¬ v 4 := u6x2 (d16665 v h) (neg2 b14) (neg2 b2) b153 b189 (neg2 b34)
  have b261 : ¬ v 261 := u16x2 (d16769 v h) (neg2 b59) (neg2 b14) (neg2 b69) b68 (neg2 b116) (neg2 b106) (neg2 b27) b25 b77 b80 (neg2 b6) b57 (neg2 b79) (neg2 b70) (neg2 b3)
  have b63 : ¬ v 63 := u4x3 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b59)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b8 : ¬ v 8 := u13x0 (d16768 v h) b63 (neg2 b59) b96 b68 (neg2 b106) (neg2 b27) b25 b77 b80 (neg2 b6) b57 (neg2 b79)
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b204 : v 204 := u4x1 (d8022 v h) b168 b25 b57
  have b49 : v 49 := u5x3 h.g34.c4346 b25 b33 b168 b57
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b279 : ¬ v 279 := u3x0 h.g46.c6582 (neg2 b204) b8
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b54 : v 54 := u5x2 h.g19.c2598 b51 b73 b55 b76
  have b132 : v 132 := u5x1 h.g43.c5999 b31 b168 b55 b63
  have b12 : ¬ v 12 := u4x1 h.g3.c313 (neg2 b3) (neg2 b49) (neg2 b54)
  have b305 : ¬ v 305 := u3x0 h.g48.c6798 (neg2 b132) b8
  have b277 : ¬ v 277 := u3x0 h.g46.c6566 (neg2 b132) b8
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b280 : v 280 := u5x4 h.g46.c6594 (neg2 b69) b277 b278 b279
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  exact u3x3 h.g46.c6591 (neg2 b280) (neg2 b248) b12

theorem d16795 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 59 ∨ ¬ v 27 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b34 : v 34 := u13x0 (d16786 v h) b153 b189 b80 (neg2 b6) b76 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b25 : ¬ v 25 := u14x0 (d16790 v h) (neg2 b34) b153 b189 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b101 : ¬ v 101 := u16x0 (d16794 v h) (neg2 b2) (neg2 b59) (neg2 b27) b153 b189 b80 (neg2 b6) b76 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b14 : ¬ v 14 := u7x1 (d16780 v h) b74 (neg2 b6) b76 b57 b17 (neg2 b3)
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b39 : v 39 := u11x0 (d16708 v h) (neg2 b34) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76 b77 b73
  exact u10x10 (d16709 v h) (neg2 b2) (neg2 b39) (neg2 b34) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76

theorem d16796 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ v 60 ∨ ¬ v 39 ∨ v 156 ∨ v 2 ∨ v 25 ∨ ¬ v 34 ∨ v 80 ∨ v 57 ∨ ¬ v 70 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  have b155 : ¬ v 155 := u5x0 (d16668 v h) (neg2 b114) b101 (neg2 b70) (neg2 b3)
  have b94 : ¬ v 94 := u3x1 h.g23.c3208 (neg2 b114) b57
  have b95 : ¬ v 95 := u5x3 h.g21.c2983 b60 b77 b78 b80
  have b63 : v 63 := u5x3 h.g21.c2986 b60 b77 b78 b80
  have b157 : v 157 := u4x3 (d16742 v h) b2 b156 b155
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b58 : ¬ v 58 := u4x2 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b63)
  exact u3x3 h.g26.c3489 (neg2 b157) (neg2 b96) b58

theorem d16797 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 27 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b34 : v 34 := u13x0 (d16786 v h) b153 b189 b80 (neg2 b6) b76 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b25 : ¬ v 25 := u14x0 (d16790 v h) (neg2 b34) b153 b189 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b2 : ¬ v 2 := u15x0 (d16795 v h) (neg2 b59) (neg2 b27) b153 b189 b80 (neg2 b6) b76 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b75 : v 75 := u4x2 h.g12.c1273 b73 b74 b76
  have b14 : ¬ v 14 := u7x1 (d16780 v h) b74 (neg2 b6) b76 b57 b17 (neg2 b3)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b39 : v 39 := u11x0 (d16708 v h) (neg2 b34) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76 b77 b73
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b114 : ¬ v 114 := u11x0 (d16796 v h) b60 (neg2 b39) b156 b2 b25 (neg2 b34) b80 b57 (neg2 b70) (neg2 b3)
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b21 : v 21 := u6x1 (d7558 v h) b17 b76 b68 b74 b66
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  exact u5x5 h.g52.c7091 (neg2 b75) b337 b338 b339 b340

theorem d16798 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 121 ∨ ¬ v 42 ∨ ¬ v 41 ∨ v 355 ∨ ¬ v 95 ∨ v 114 ∨ ¬ v 69 ∨ v 57 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b216 : v 216 := u2x1 h.g53.c7216 (neg2 b356)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b213 : ¬ v 213 := u3x0 h.g30.c3841 (neg2 b69) b14
  have b49 : v 49 := u6x0 (d16366 v h) (neg2 b95) b355 b214 b57 b114
  have b215 : v 215 := u4x3 h.g30.c3863 (neg2 b216) b213 b214
  have b50 : ¬ v 50 := u4x3 h.g8.c701 (neg2 b41) (neg2 b42) (neg2 b49)
  have b92 : v 92 := u2x1 h.g30.c3855 (neg2 b215)
  exact u3x3 h.g23.c3256 (neg2 b121) (neg2 b92) b50

theorem d16799 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 2 ∨ v 59 ∨ ¬ v 27 ∨ v 25 ∨ ¬ v 34 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b4 : ¬ v 4 := u9x0 (d16699 v h) b189 b153 (neg2 b69) (neg2 b2) b80 b59 (neg2 b6) (neg2 b70)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b26 : ¬ v 26 := u10x0 (d16673 v h) (neg2 b27) b189 b153 (neg2 b2) b68 (neg2 b106) b59 b25 (neg2 b79)
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b62 : v 62 := u5x2 h.g21.c2920 b59 b73 (neg2 b95) b76
  have b58 : ¬ v 58 := u6x0 (d16682 v h) (neg2 b34) b189 b153 (neg2 b2) (neg2 b62)
  have b355 : ¬ v 355 := u4x0 (d8776 v h) b58 b59 b265
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b199 : ¬ v 199 := u3x1 h.g53.c7219 (neg2 b356) b59
  have b194 : ¬ v 194 := u3x1 h.g53.c7218 (neg2 b356) b58
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b41 : v 41 := u5x2 h.g34.c4277 b17 b33 b199 b57
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b42 : v 42 := u5x4 (d8903 v h) b18 b58 (neg2 b266) b199
  have b122 : v 122 := u4x0 h.g34.c4365 b158 b194 b230
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b14 : v 14 := u10x0 (d16798 v h) (neg2 b121) (neg2 b42) (neg2 b41) b355 (neg2 b95) b114 (neg2 b69) b57 (neg2 b70)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b38 : ¬ v 38 := u4x1 h.g7.c627 (neg2 b34) (neg2 b42) (neg2 b46)
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d16800 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 59 ∨ ¬ v 27 ∨ v 25 ∨ ¬ v 34 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b101 : ¬ v 101 := u18x0 (d16799 v h) (neg2 b2) b59 (neg2 b27) b25 (neg2 b34) b153 b189 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) (neg2 b3) b33
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b14 : ¬ v 14 := u7x1 (d16780 v h) b74 (neg2 b6) b76 b57 b17 (neg2 b3)
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b39 : v 39 := u11x0 (d16708 v h) (neg2 b34) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76 b77 b73
  exact u10x10 (d16709 v h) (neg2 b2) (neg2 b39) (neg2 b34) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76

theorem d16801 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b34 : v 34 := u13x0 (d16786 v h) b153 b189 b80 (neg2 b6) b76 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b25 : ¬ v 25 := u14x0 (d16790 v h) (neg2 b34) b153 b189 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b59 : ¬ v 59 := u14x0 (d16797 v h) (neg2 b27) b153 b189 b80 (neg2 b6) b76 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b2 : ¬ v 2 := u17x0 (d16800 v h) b59 (neg2 b27) b25 (neg2 b34) b153 b189 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) (neg2 b3) b33
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u4x2 h.g12.c1273 b73 b74 b76
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b14 : ¬ v 14 := u7x1 (d16780 v h) b74 (neg2 b6) b76 b57 b17 (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b62 : v 62 := u19x1 (d16716 v h) b189 b14 (neg2 b27) b74 b120 b156 b80 b59 (neg2 b6) b76 b151 b115 b25 b18 b17 (neg2 b70) b71 b33
  exact u14x14 (d16719 v h) b153 (neg2 b62) b189 (neg2 b8) b101 (neg2 b63) b14 b74 b80 (neg2 b6) b76 b25 b73 (neg2 b79)

theorem d16802 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 26 ∨ v 27 ∨ v 25 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : v 74 := u5x2 h.g14.c1683 b27 b73 (neg2 b79) b76
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b344 : v 344 := u5x4 h.g52.c7124 (neg2 b79) b341 b342 b343
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b252 : v 252 := u2x1 h.g52.c7116 (neg2 b344)
  have b28 : v 28 := u3x2 h.g52.c7120 (neg2 b344) (neg2 b240)
  have b31 : v 31 := u3x2 h.g46.c6526 (neg2 b272) (neg2 b252)
  have b250 : v 250 := u4x2 h.g33.c4095 (neg2 b252) b249 b251
  have b14 : v 14 := u3x2 h.g32.c4081 (neg2 b250) (neg2 b70)
  have b49 : ¬ v 49 := u7x1 (d16793 v h) (neg2 b41) (neg2 b14) (neg2 b6) b76 b73 (neg2 b3)
  have b8 : ¬ v 8 := u4x0 h.g3.c245 (neg2 b14) (neg2 b28) (neg2 b31)
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  exact u3x3 (d12732 v h) b261 b8 (neg2 b168)

theorem d16803 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 189 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b34 : v 34 := u13x0 (d16786 v h) b153 b189 b80 (neg2 b6) b76 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b25 : ¬ v 25 := u14x0 (d16790 v h) (neg2 b34) b153 b189 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b27 : ¬ v 27 := u13x0 (d16801 v h) b153 b189 b80 (neg2 b6) b76 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b78 : ¬ v 78 := u5x2 h.g14.c1692 b27 b73 (neg2 b79) b76
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b74 : v 74 := u5x2 h.g14.c1683 b27 b73 (neg2 b79) b76
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b26 : ¬ v 26 := u7x5 (d9148 v h) (neg2 b30) b189 (neg2 b34) b225 b153 (neg2 b2)
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b158 : ¬ v 158 := u12x0 (d16802 v h) b26 b27 b25 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) (neg2 b3)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b59 : ¬ v 59 := u21x1 (d16784 v h) b158 b235 (neg2 b69) (neg2 b30) b78 b27 b25 b77 (neg2 b2) b153 b189 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b70) (neg2 b3) b33
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b62 : v 62 := u5x2 h.g21.c2920 b59 b73 (neg2 b95) b76
  have b60 : v 60 := u5x0 h.g21.c2983 b77 b78 (neg2 b95) b80
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b344 : ¬ v 344 := u2x0 h.g52.c7116 b252
  have b28 : ¬ v 28 := u4x0 h.g7.c608 (neg2 b30) (neg2 b60) (neg2 b62)
  have b343 : v 343 := u5x3 h.g52.c7124 (neg2 b79) b341 b342 b344
  exact u3x3 h.g52.c7112 (neg2 b343) (neg2 b204) b28

theorem d16805 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 153 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : v 49 := u4x2 (d8010 v h) b57 (neg2 b153) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b74 : v 74 := u7x1 (d11908 v h) (neg2 b49) b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b75 : v 75 := u8x0 (d16757 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b152 : v 152 := u4x1 (d16319 v h) (neg2 b153) b150 b151
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g25.c3454 (neg2 b152) (neg2 b84) b33

theorem d16806 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b199 : v 199 := u4x2 (d8004 v h) (neg2 b153) b57 b17
  have b327 : ¬ v 327 := u3x0 h.g50.c6977 (neg2 b153) b57
  have b299 : ¬ v 299 := u3x0 h.g48.c6745 (neg2 b153) b57
  have b49 : v 49 := u4x2 (d8010 v h) b57 (neg2 b153) b17
  have b383 : ¬ v 383 := u3x0 h.g56.c7441 (neg2 b153) b57
  have b355 : ¬ v 355 := u3x0 h.g53.c7209 (neg2 b153) b57
  have b59 : v 59 := u4x0 (d13273 v h) (neg2 b153) b57 (neg2 b199)
  have b25 : ¬ v 25 := u9x0 (d16805 v h) (neg2 b153) (neg2 b6) b76 b57 b17 (neg2 b79) (neg2 b3) b33
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b204 : v 204 := u5x3 h.g34.c4349 b25 b33 (neg2 b153) b57
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b8 : ¬ v 8 := u4x1 h.g4.c350 (neg2 b6) (neg2 b59) (neg2 b60)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b74 : v 74 := u7x0 (d16780 v h) (neg2 b14) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b41 : ¬ v 41 := u7x0 (d16793 v h) (neg2 b49) (neg2 b14) (neg2 b6) b76 b73 (neg2 b3)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b152 : v 152 := u4x1 (d16319 v h) (neg2 b153) b150 b151
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  exact u2x2 h.g25.c3449 (neg2 b152) b88

theorem d16807 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 189 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : v 41 := u4x0 (d8016 v h) b57 (neg2 b189) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b74 : v 74 := u7x3 (d12203 v h) (neg2 b41) (neg2 b3) b76 (neg2 b6) b73 (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b75 : v 75 := u8x0 (d16757 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b188 : v 188 := u4x1 (d16337 v h) (neg2 b189) b186 b187
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g28.c3686 (neg2 b188) (neg2 b84) b33

theorem d16808 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b153 : ¬ v 153 := u10x0 (d16806 v h) b80 (neg2 b6) b76 b57 b17 (neg2 b79) (neg2 b70) (neg2 b3) b33
  have b189 : v 189 := u12x1 (d16803 v h) b153 b80 (neg2 b6) b76 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b163 : v 163 := u4x3 (d7998 v h) (neg2 b189) b17 b57
  have b41 : v 41 := u4x0 (d8016 v h) b57 (neg2 b189) b17
  have b25 : ¬ v 25 := u9x0 (d16807 v h) (neg2 b189) (neg2 b6) b76 b57 b17 (neg2 b79) (neg2 b3) b33
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b168 : v 168 := u5x2 h.g34.c4343 b25 b33 (neg2 b189) b57
  have b8 : ¬ v 8 := u6x2 (d9847 v h) b57 (neg2 b189) (neg2 b168) (neg2 b6) (neg2 b163)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b74 : v 74 := u7x0 (d16780 v h) (neg2 b14) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b49 : ¬ v 49 := u7x1 (d16793 v h) (neg2 b41) (neg2 b14) (neg2 b6) b76 b73 (neg2 b3)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b188 : v 188 := u4x1 (d16337 v h) (neg2 b189) b186 b187
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  exact u2x2 h.g28.c3681 (neg2 b188) b92

theorem d16809 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 153 ∨ v 189 ∨ ¬ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b74 : v 74 := u5x2 h.g14.c1684 b27 b73 (neg2 b79) (neg2 b80)
  have b30 : v 30 := u5x2 h.g14.c1702 b27 b73 (neg2 b79) (neg2 b80)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b75 : v 75 := u8x0 (d16757 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b14 : ¬ v 14 := u8x0 (d16759 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b213 : ¬ v 213 := u3x0 h.g30.c3841 (neg2 b69) b14
  have b177 : ¬ v 177 := u3x0 h.g27.c3609 (neg2 b69) b14
  have b26 : v 26 := u8x6 (d12277 v h) (neg2 b80) b120 b156 b119 b155 b154 b118
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b34 : ¬ v 34 := u7x2 (d9148 v h) (neg2 b30) b189 b225 b153 (neg2 b26) (neg2 b2)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b39 : v 39 := u5x1 h.g43.c5883 b14 b158 b194 b230
  have b144 : ¬ v 144 := u5x1 h.g43.c5856 b14 b158 b194 b230
  have b31 : ¬ v 31 := u4x1 h.g6.c530 (neg2 b30) (neg2 b38) (neg2 b39)
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d16810 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 106 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr z))
  have b74 : ¬ v 74 := u4x2 (d13129 v h) (neg2 b196) (neg2 b106) b101
  exact u2x2 h.g22.c3135 (neg2 b106) b74

theorem d16811 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 5 ∨ v 11 ∨ v 22 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b209 : v 209 := u5x2 (d8301 v h) b11 b22 (neg2 b68) b5
  exact u2x2 (d7956 v h) (neg2 b209) b11

theorem d16812 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 194 ∨ v 34 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b274 : v 274 := u5x3 (d16442 v h) (neg2 b194) b153 b34 b2
  exact u2x2 (d12936 v h) b2 (neg2 b274)

theorem d16815 (v : Nat → Prop) (h : Inputs v) : v 219 ∨ v 15 ∨ ¬ v 66 ∨ v 183 ∨ v 255 := by
  apply Classical.byContradiction
  intro rejected
  have b219 : ¬ v 219 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b253 : v 253 := u6x4 (d8288 v h) b15 b255 b219 b183 (neg2 b66)
  exact u2x2 (d7965 v h) (neg2 b253) b15

theorem d16816 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 13 ∨ v 180 ∨ v 214 ∨ v 250 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b249 : v 249 := u6x5 (d8401 v h) (neg2 b68) b214 b180 b250 b13
  exact u2x2 (d7964 v h) (neg2 b249) b13

theorem d16820 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 13 ∨ v 250 ∨ v 178 ∨ v 214 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b177 : v 177 := u6x5 (d15272 v h) (neg2 b68) b250 b214 b178 b13
  exact u2x2 (d7950 v h) (neg2 b177) b13

theorem d16824 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 199 ∨ v 235 ∨ ¬ v 8 ∨ v 163 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : ¬ v 17 := u7x4 (d9935 v h) (neg2 b12) (neg2 b3) (neg2 b8) b163 b235 b199
  exact u4x4 (d7993 v h) b235 b163 b199 b17

theorem d16825 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 36 ∨ v 3 ∨ v 7 ∨ v 307 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b261 : v 261 := u7x6 (d12772 v h) b307 b3 b36 b189 b7 b204
  exact u2x2 (d8054 v h) (neg2 b261) b3

theorem d16826 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ v 44 ∨ v 2 ∨ v 11 ∨ v 8 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b305 : v 305 := u7x4 (d16367 v h) (neg2 b132) b44 b2 b11 b8 b4
  exact u3x3 h.g48.c6798 (neg2 b305) (neg2 b132) b8

theorem d16827 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 18 ∨ v 11 ∨ ¬ v 75 ∨ v 12 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b176 : v 176 := u7x3 (d11173 v h) b22 b18 b11 b69 (neg2 b75) b12
  exact u4x4 (d15219 v h) (neg2 b176) b22 b12 b18

theorem d16828 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 85 ∨ v 69 ∨ v 87 ∨ v 46 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b101 : v 101 := u7x6 (d13268 v h) b42 b46 b87 b85 b71 b69
  exact u2x2 h.g22.c3094 (neg2 b101) b69

theorem d16830 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 6 ∨ v 79 ∨ v 77 ∨ ¬ v 5 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b111 : v 111 := u7x3 (d14921 v h) b78 b79 (neg2 b95) b77 (neg2 b5) (neg2 b6)
  exact u2x2 h.g22.c3176 (neg2 b111) b79

theorem d16831 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 35 ∨ v 27 ∨ v 25 ∨ ¬ v 33 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : v 19 := u7x5 (d15599 v h) (neg2 b79) b25 b27 b35 (neg2 b33) b5
  exact u3x3 (d8738 v h) b35 b5 (neg2 b19)

theorem d16834 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 235 ∨ v 127 ∨ v 51 ∨ ¬ v 49 ∨ v 199 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : v 55 := u8x2 (d8191 v h) b17 (neg2 b49) b199 b235 b51 (neg2 b53) b127
  exact u6x6 (d8198 v h) (neg2 b55) (neg2 b49) b127 b199 b235 (neg2 b53)

theorem d16839 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 75 ∨ v 6 ∨ v 76 ∨ ¬ v 69 ∨ ¬ v 41 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u8x7 (d10763 v h) b75 b76 b43 (neg2 b41) b73 (neg2 b69) b6
  exact u2x2 (d7925 v h) (neg2 b69) b3

theorem d16840 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 69 ∨ v 250 ∨ v 142 ∨ v 14 ∨ v 178 ∨ v 214 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b249 : v 249 := u8x7 (d11678 v h) (neg2 b72) (neg2 b69) b250 b142 b214 b178 b14
  exact u3x3 h.g32.c4073 (neg2 b249) (neg2 b69) b14

theorem d16843 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 30 ∨ v 69 ∨ v 71 ∨ ¬ v 25 ∨ ¬ v 17 ∨ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u8x1 (d12365 v h) (neg2 b41) (neg2 b30) b71 b72 b69 (neg2 b17) (neg2 b25)
  exact u7x7 (d15870 v h) (neg2 b41) b18 b71 b72 b69 (neg2 b25) (neg2 b17)

theorem d16844 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 68 ∨ ¬ v 78 ∨ v 238 ∨ v 202 ∨ v 28 ∨ v 166 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b164 : v 164 := u8x7 (d15341 v h) (neg2 b68) (neg2 b78) b166 b238 b202 b7 b28
  exact u2x2 (d7948 v h) (neg2 b164) b7

theorem d16845 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 163 ∨ ¬ v 29 ∨ v 199 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u8x7 (d15861 v h) (neg2 b29) (neg2 b34) b235 b199 (neg2 b26) b163 (neg2 b25)
  exact u4x4 (d7993 v h) b235 b163 b199 b17

theorem d16846 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 6 ∨ ¬ v 70 ∨ v 74 ∨ v 27 ∨ ¬ v 69 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : ¬ v 25 := u8x6 (d15945 v h) b76 (neg2 b77) (neg2 b70) b74 b27 (neg2 b69) b6
  exact u2x2 (d7927 v h) (neg2 b77) b25

theorem d16851 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 73 ∨ v 22 ∨ v 247 ∨ v 211 ∨ v 139 ∨ v 12 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b137 : v 137 := u9x7 (d16127 v h) (neg2 b73) b247 b139 b211 (neg2 b75) b22 b12 b6
  exact u3x3 h.g24.c3353 (neg2 b137) (neg2 b73) b22

theorem d16867 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 70 ∨ ¬ v 6 ∨ v 59 ∨ v 27 ∨ v 80 ∨ v 77 ∨ v 8 ∨ v 261 ∨ ¬ v 5 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : v 35 := u12x7 (d12907 v h) (neg2 b72) b261 b80 b8 b77 b78 b27 (neg2 b5) (neg2 b6) (neg2 b70) b59
  exact u6x6 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) (neg2 b35) b78

theorem d16875 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 3 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr z))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  exact u4x4 (d16445 v h) (neg2 b72) b10 b3 (neg2 b70)

theorem d16876 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 57 ∨ v 41 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  exact u4x4 (d9143 v h) b58 (neg2 b194) b57 (neg2 b158)

theorem d16877 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 21 ∨ v 68 ∨ v 66 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b106 : v 106 := u5x4 (d12678 v h) b17 b21 b68 b66
  exact u2x2 h.g22.c3135 (neg2 b106) b74

theorem d16878 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 107 ∨ v 116 ∨ ¬ v 17 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b19 : v 19 := u3x2 h.g28.c3742 (neg2 b197) (neg2 b75)
  have b49 : ¬ v 49 := u4x2 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b51)
  have b115 : ¬ v 115 := u3x0 h.g23.c3215 (neg2 b91) b49
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  exact u3x3 (d16324 v h) b116 b114 b115

theorem d16879 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 21 ∨ ¬ v 11 ∨ v 189 ∨ v 153 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x0 h.g0.c51 (neg2 b11) (neg2 b21) (neg2 b22)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b5 : ¬ v 5 := u4x0 h.g0.c44 (neg2 b11) (neg2 b19) (neg2 b22)
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  exact u4x4 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35) (neg2 b37)

theorem d16880 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ ¬ v 122 ∨ v 121 ∨ v 120 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  exact u2x2 h.g23.c3234 (neg2 b119) b82

theorem d16881 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 70 ∨ ¬ v 122 ∨ v 121 ∨ v 120 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  exact u3x3 h.g23.c3236 (neg2 b119) (neg2 b70) b4

theorem d16882 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 86 ∨ ¬ v 122 ∨ v 121 ∨ v 120 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  exact u3x3 h.g23.c3239 (neg2 b119) (neg2 b86) b42

theorem d16883 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 18 ∨ ¬ v 122 ∨ v 121 ∨ v 120 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  exact u3x3 h.g23.c3237 (neg2 b119) (neg2 b74) b18

theorem d16886 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 78 ∨ ¬ v 122 ∨ v 121 ∨ v 120 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  exact u3x3 h.g23.c3238 (neg2 b119) (neg2 b78) b26

theorem d16887 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 157 ∨ v 156 ∨ ¬ v 158 ∨ v 154 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  exact u2x2 h.g25.c3466 (neg2 b155) b86

theorem d16888 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 34 ∨ v 157 ∨ v 156 ∨ ¬ v 158 ∨ v 154 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  exact u3x3 h.g25.c3471 (neg2 b155) (neg2 b82) b34

theorem d16889 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 70 ∨ v 157 ∨ v 156 ∨ ¬ v 158 ∨ v 154 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  exact u3x3 h.g25.c3468 (neg2 b155) (neg2 b70) b4

theorem d16890 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 18 ∨ v 157 ∨ v 156 ∨ ¬ v 158 ∨ v 154 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  exact u3x3 h.g25.c3469 (neg2 b155) (neg2 b74) b18

theorem d16893 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 78 ∨ v 157 ∨ v 156 ∨ ¬ v 158 ∨ v 154 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  exact u3x3 h.g25.c3470 (neg2 b155) (neg2 b78) b26

theorem d16894 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 194 ∨ v 190 ∨ v 192 ∨ v 193 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b191 : v 191 := u5x2 h.g28.c3722 (neg2 b194) b190 b192 b193
  exact u2x2 h.g28.c3698 (neg2 b191) b90

theorem d16895 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 34 ∨ ¬ v 194 ∨ v 190 ∨ v 192 ∨ v 193 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b191 : v 191 := u5x2 h.g28.c3722 (neg2 b194) b190 b192 b193
  exact u3x3 h.g28.c3703 (neg2 b191) (neg2 b82) b34

theorem d16896 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 70 ∨ ¬ v 194 ∨ v 190 ∨ v 192 ∨ v 193 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b191 : v 191 := u5x2 h.g28.c3722 (neg2 b194) b190 b192 b193
  exact u3x3 h.g28.c3700 (neg2 b191) (neg2 b70) b4

theorem d16897 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 86 ∨ ¬ v 194 ∨ v 190 ∨ v 192 ∨ v 193 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b191 : v 191 := u5x2 h.g28.c3722 (neg2 b194) b190 b192 b193
  exact u3x3 h.g28.c3704 (neg2 b191) (neg2 b86) b42

theorem d16898 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 18 ∨ ¬ v 194 ∨ v 190 ∨ v 192 ∨ v 193 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b191 : v 191 := u5x2 h.g28.c3722 (neg2 b194) b190 b192 b193
  exact u3x3 h.g28.c3701 (neg2 b191) (neg2 b74) b18

theorem d16900 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 78 ∨ ¬ v 194 ∨ v 190 ∨ v 192 ∨ v 193 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b191 : v 191 := u5x2 h.g28.c3722 (neg2 b194) b190 b192 b193
  exact u3x3 h.g28.c3702 (neg2 b191) (neg2 b78) b26

theorem d16901 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 226 ∨ ¬ v 230 ∨ v 228 ∨ v 229 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b227 : v 227 := u5x2 h.g31.c3954 (neg2 b230) b226 b228 b229
  exact u2x2 h.g31.c3930 (neg2 b227) b94

theorem d16902 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 34 ∨ v 226 ∨ ¬ v 230 ∨ v 228 ∨ v 229 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b227 : v 227 := u5x2 h.g31.c3954 (neg2 b230) b226 b228 b229
  exact u3x3 h.g31.c3935 (neg2 b227) (neg2 b82) b34

theorem d16903 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 70 ∨ v 226 ∨ ¬ v 230 ∨ v 228 ∨ v 229 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b227 : v 227 := u5x2 h.g31.c3954 (neg2 b230) b226 b228 b229
  exact u3x3 h.g31.c3932 (neg2 b227) (neg2 b70) b4

theorem d16904 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 86 ∨ v 226 ∨ ¬ v 230 ∨ v 228 ∨ v 229 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b227 : v 227 := u5x2 h.g31.c3954 (neg2 b230) b226 b228 b229
  exact u3x3 h.g31.c3936 (neg2 b227) (neg2 b86) b42

theorem d16905 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 18 ∨ v 226 ∨ ¬ v 230 ∨ v 228 ∨ v 229 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b227 : v 227 := u5x2 h.g31.c3954 (neg2 b230) b226 b228 b229
  exact u3x3 h.g31.c3933 (neg2 b227) (neg2 b74) b18

theorem d16907 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 78 ∨ v 226 ∨ ¬ v 230 ∨ v 228 ∨ v 229 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b227 : v 227 := u5x2 h.g31.c3954 (neg2 b230) b226 b228 b229
  exact u3x3 h.g31.c3934 (neg2 b227) (neg2 b78) b26

theorem d16908 (v : Nat → Prop) (h : Inputs v) : v 244 ∨ v 274 ∨ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : ¬ v 244 := fun z => rejected (Or.inl z)
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr z))
  have b276 : v 276 := u3x2 (d16327 v h) b274 b275
  exact u2x2 h.g46.c6553 (neg2 b276) b244

theorem d16909 (v : Nat → Prop) (h : Inputs v) : v 274 ∨ v 275 ∨ ¬ v 256 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b274 : ¬ v 274 := fun z => rejected (Or.inl z)
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b276 : ¬ v 276 := u3x0 h.g46.c6560 (neg2 b256) b15
  exact u3x3 (d16327 v h) b274 b275 b276

theorem d16910 (v : Nat → Prop) (h : Inputs v) : v 274 ∨ v 275 ∨ ¬ v 240 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b274 : ¬ v 274 := fun z => rejected (Or.inl z)
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  exact u3x3 (d16327 v h) b274 b275 b276

theorem d16911 (v : Nat → Prop) (h : Inputs v) : v 274 ∨ v 275 ∨ v 5 ∨ ¬ v 235 := by
  apply Classical.byContradiction
  intro rejected
  have b274 : ¬ v 274 := fun z => rejected (Or.inl z)
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  exact u3x3 (d16327 v h) b274 b275 b276

theorem d16912 (v : Nat → Prop) (h : Inputs v) : v 274 ∨ v 275 ∨ ¬ v 252 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b274 : ¬ v 274 := fun z => rejected (Or.inl z)
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b276 : ¬ v 276 := u3x0 h.g46.c6559 (neg2 b252) b13
  exact u3x3 (d16327 v h) b274 b275 b276

theorem d16913 (v : Nat → Prop) (h : Inputs v) : v 274 ∨ v 275 ∨ ¬ v 248 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b274 : ¬ v 274 := fun z => rejected (Or.inl z)
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  exact u3x3 (d16327 v h) b274 b275 b276

theorem d16914 (v : Nat → Prop) (h : Inputs v) : v 274 ∨ v 275 ∨ v 2 ∨ ¬ v 230 := by
  apply Classical.byContradiction
  intro rejected
  have b274 : ¬ v 274 := fun z => rejected (Or.inl z)
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  exact u3x3 (d16327 v h) b274 b275 b276

theorem d16915 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ v 279 ∨ ¬ v 69 ∨ v 277 ∨ v 280 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : ¬ v 172 := fun z => rejected (Or.inl z)
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b278 : v 278 := u5x2 h.g46.c6594 (neg2 b69) b277 b279 b280
  exact u2x2 h.g46.c6570 (neg2 b278) b172

theorem d16916 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 163 ∨ v 279 ∨ ¬ v 69 ∨ v 277 ∨ v 280 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b278 : v 278 := u5x2 h.g46.c6594 (neg2 b69) b277 b279 b280
  exact u3x3 h.g46.c6573 (neg2 b278) (neg2 b163) b6

theorem d16919 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 158 ∨ v 279 ∨ ¬ v 69 ∨ v 277 ∨ v 280 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b278 : v 278 := u5x2 h.g46.c6594 (neg2 b69) b277 b279 b280
  exact u3x3 h.g46.c6572 (neg2 b278) (neg2 b158) b4

theorem d16920 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 168 ∨ v 279 ∨ ¬ v 69 ∨ v 277 ∨ v 280 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b278 : v 278 := u5x2 h.g46.c6594 (neg2 b69) b277 b279 b280
  exact u3x3 h.g46.c6574 (neg2 b278) (neg2 b168) b8

theorem d16922 (v : Nat → Prop) (h : Inputs v) : v 244 ∨ ¬ v 73 ∨ v 282 ∨ v 283 ∨ v 281 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : ¬ v 244 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  exact u2x2 h.g47.c6619 (neg2 b284) b244

theorem d16923 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 23 ∨ ¬ v 73 ∨ v 282 ∨ v 283 ∨ v 281 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  exact u3x3 h.g47.c6625 (neg2 b284) (neg2 b252) b23

theorem d16924 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 24 ∨ ¬ v 73 ∨ v 282 ∨ v 283 ∨ v 281 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  exact u3x3 h.g47.c6626 (neg2 b284) (neg2 b256) b24

theorem d16925 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 20 ∨ ¬ v 73 ∨ v 282 ∨ v 283 ∨ v 281 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  exact u3x3 h.g47.c6623 (neg2 b284) (neg2 b240) b20

theorem d16926 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 235 ∨ ¬ v 73 ∨ v 282 ∨ v 283 ∨ v 281 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  exact u3x3 h.g47.c6622 (neg2 b284) (neg2 b235) b19

theorem d16927 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 22 ∨ ¬ v 73 ∨ v 282 ∨ v 283 ∨ v 281 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  exact u3x3 h.g47.c6624 (neg2 b284) (neg2 b248) b22

theorem d16928 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 18 ∨ ¬ v 73 ∨ v 282 ∨ v 283 ∨ v 281 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  exact u3x3 h.g47.c6621 (neg2 b284) (neg2 b230) b18

theorem d16929 (v : Nat → Prop) (h : Inputs v) : v 244 ∨ ¬ v 77 ∨ v 286 ∨ v 285 ∨ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : ¬ v 244 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b287 : ¬ v 287 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b288 : v 288 := u5x4 h.g47.c6660 (neg2 b77) b285 b286 b287
  exact u2x2 h.g47.c6652 (neg2 b288) b244

theorem d16930 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 31 ∨ ¬ v 77 ∨ v 286 ∨ v 285 ∨ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : ¬ v 287 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b288 : v 288 := u5x4 h.g47.c6660 (neg2 b77) b285 b286 b287
  exact u3x3 h.g47.c6658 (neg2 b288) (neg2 b252) b31

theorem d16931 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 235 ∨ ¬ v 77 ∨ v 286 ∨ v 285 ∨ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : ¬ v 287 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b288 : v 288 := u5x4 h.g47.c6660 (neg2 b77) b285 b286 b287
  exact u3x3 h.g47.c6655 (neg2 b288) (neg2 b235) b27

theorem d16932 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 32 ∨ ¬ v 77 ∨ v 286 ∨ v 285 ∨ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : ¬ v 287 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b288 : v 288 := u5x4 h.g47.c6660 (neg2 b77) b285 b286 b287
  exact u3x3 h.g47.c6659 (neg2 b288) (neg2 b256) b32

theorem d16933 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 28 ∨ ¬ v 77 ∨ v 286 ∨ v 285 ∨ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : ¬ v 287 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b288 : v 288 := u5x4 h.g47.c6660 (neg2 b77) b285 b286 b287
  exact u3x3 h.g47.c6656 (neg2 b288) (neg2 b240) b28

theorem d16934 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 30 ∨ ¬ v 77 ∨ v 286 ∨ v 285 ∨ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : ¬ v 287 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b288 : v 288 := u5x4 h.g47.c6660 (neg2 b77) b285 b286 b287
  exact u3x3 h.g47.c6657 (neg2 b288) (neg2 b248) b30

theorem d16935 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 230 ∨ ¬ v 77 ∨ v 286 ∨ v 285 ∨ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : ¬ v 287 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b288 : v 288 := u5x4 h.g47.c6660 (neg2 b77) b285 b286 b287
  exact u3x3 h.g47.c6654 (neg2 b288) (neg2 b230) b26

theorem d16937 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 34 ∨ ¬ v 81 ∨ v 289 ∨ v 290 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b291 : v 291 := u4x3 h.g47.c6685 (neg2 b81) b289 b290
  exact u3x3 h.g47.c6679 (neg2 b291) (neg2 b230) b34

theorem d16947 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 235 ∨ ¬ v 85 ∨ v 293 ∨ v 292 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b294 : v 294 := u4x3 h.g47.c6710 (neg2 b85) b292 b293
  exact u3x3 h.g47.c6705 (neg2 b294) (neg2 b235) b43

theorem d16948 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 46 ∨ ¬ v 85 ∨ v 293 ∨ v 292 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b294 : v 294 := u4x3 h.g47.c6710 (neg2 b85) b292 b293
  exact u3x3 h.g47.c6707 (neg2 b294) (neg2 b248) b46

theorem d16952 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 51 ∨ ¬ v 89 ∨ v 296 ∨ v 295 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b297 : v 297 := u4x3 h.g48.c6735 (neg2 b89) b295 b296
  exact u3x3 h.g48.c6730 (neg2 b297) (neg2 b235) b51

theorem d16957 (v : Nat → Prop) (h : Inputs v) : v 248 ∨ ¬ v 66 ∨ v 302 ∨ v 303 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : ¬ v 248 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b304 : v 304 := u4x3 (d16336 v h) (neg2 b66) b302 b303
  exact u2x2 h.g48.c6785 (neg2 b304) b248

theorem d16958 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 9 ∨ ¬ v 66 ∨ v 302 ∨ v 303 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b304 : v 304 := u4x3 (d16336 v h) (neg2 b66) b302 b303
  exact u3x3 h.g48.c6790 (neg2 b304) (neg2 b244) b9

theorem d16959 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 15 ∨ ¬ v 66 ∨ v 302 ∨ v 303 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b304 : v 304 := u4x3 (d16336 v h) (neg2 b66) b302 b303
  exact u3x3 h.g48.c6792 (neg2 b304) (neg2 b256) b15

theorem d16960 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 7 ∨ ¬ v 66 ∨ v 302 ∨ v 303 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b304 : v 304 := u4x3 (d16336 v h) (neg2 b66) b302 b303
  exact u3x3 h.g48.c6789 (neg2 b304) (neg2 b240) b7

theorem d16961 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 235 ∨ ¬ v 66 ∨ v 302 ∨ v 303 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b304 : v 304 := u4x3 (d16336 v h) (neg2 b66) b302 b303
  exact u3x3 h.g48.c6788 (neg2 b304) (neg2 b235) b5

theorem d16964 (v : Nat → Prop) (h : Inputs v) : v 176 ∨ v 308 ∨ v 305 ∨ v 307 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b176 : ¬ v 176 := fun z => rejected (Or.inl z)
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inl z))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  exact u2x2 h.g48.c6802 (neg2 b306) b176

theorem d16965 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 163 ∨ v 308 ∨ v 305 ∨ v 307 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  exact u3x3 h.g48.c6805 (neg2 b306) (neg2 b163) b6

theorem d16967 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 172 ∨ v 308 ∨ v 305 ∨ v 307 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  exact u3x3 h.g48.c6807 (neg2 b306) (neg2 b172) b10

theorem d16969 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 158 ∨ v 308 ∨ v 305 ∨ v 307 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  exact u3x3 h.g48.c6804 (neg2 b306) (neg2 b158) b4

theorem d16971 (v : Nat → Prop) (h : Inputs v) : v 248 ∨ v 310 ∨ ¬ v 74 ∨ v 311 ∨ v 309 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : ¬ v 248 := fun z => rejected (Or.inl z)
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  exact u2x2 h.g49.c6851 (neg2 b312) b248

theorem d16972 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 23 ∨ v 310 ∨ ¬ v 74 ∨ v 311 ∨ v 309 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  exact u3x3 h.g49.c6857 (neg2 b312) (neg2 b252) b23

theorem d16973 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 24 ∨ v 310 ∨ ¬ v 74 ∨ v 311 ∨ v 309 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  exact u3x3 h.g49.c6858 (neg2 b312) (neg2 b256) b24

theorem d16974 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 20 ∨ v 310 ∨ ¬ v 74 ∨ v 311 ∨ v 309 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  exact u3x3 h.g49.c6855 (neg2 b312) (neg2 b240) b20

theorem d16975 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 235 ∨ v 310 ∨ ¬ v 74 ∨ v 311 ∨ v 309 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  exact u3x3 h.g49.c6854 (neg2 b312) (neg2 b235) b19

theorem d16976 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 21 ∨ v 310 ∨ ¬ v 74 ∨ v 311 ∨ v 309 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  exact u3x3 h.g49.c6856 (neg2 b312) (neg2 b244) b21

theorem d16977 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 18 ∨ v 310 ∨ ¬ v 74 ∨ v 311 ∨ v 309 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  exact u3x3 h.g49.c6853 (neg2 b312) (neg2 b230) b18

theorem d16978 (v : Nat → Prop) (h : Inputs v) : v 248 ∨ v 315 ∨ ¬ v 78 ∨ v 314 ∨ v 313 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : ¬ v 248 := fun z => rejected (Or.inl z)
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b316 : v 316 := u5x4 h.g49.c6892 (neg2 b78) b313 b314 b315
  exact u2x2 h.g49.c6884 (neg2 b316) b248

theorem d16979 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 31 ∨ v 315 ∨ ¬ v 78 ∨ v 314 ∨ v 313 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b316 : v 316 := u5x4 h.g49.c6892 (neg2 b78) b313 b314 b315
  exact u3x3 h.g49.c6890 (neg2 b316) (neg2 b252) b31

theorem d16980 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 235 ∨ v 315 ∨ ¬ v 78 ∨ v 314 ∨ v 313 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b316 : v 316 := u5x4 h.g49.c6892 (neg2 b78) b313 b314 b315
  exact u3x3 h.g49.c6887 (neg2 b316) (neg2 b235) b27

theorem d16981 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 32 ∨ v 315 ∨ ¬ v 78 ∨ v 314 ∨ v 313 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b316 : v 316 := u5x4 h.g49.c6892 (neg2 b78) b313 b314 b315
  exact u3x3 h.g49.c6891 (neg2 b316) (neg2 b256) b32

theorem d16982 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 28 ∨ v 315 ∨ ¬ v 78 ∨ v 314 ∨ v 313 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b316 : v 316 := u5x4 h.g49.c6892 (neg2 b78) b313 b314 b315
  exact u3x3 h.g49.c6888 (neg2 b316) (neg2 b240) b28

theorem d16983 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 29 ∨ v 315 ∨ ¬ v 78 ∨ v 314 ∨ v 313 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b316 : v 316 := u5x4 h.g49.c6892 (neg2 b78) b313 b314 b315
  exact u3x3 h.g49.c6889 (neg2 b316) (neg2 b244) b29

theorem d16984 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 230 ∨ v 315 ∨ ¬ v 78 ∨ v 314 ∨ v 313 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b316 : v 316 := u5x4 h.g49.c6892 (neg2 b78) b313 b314 b315
  exact u3x3 h.g49.c6886 (neg2 b316) (neg2 b230) b26

theorem d16985 (v : Nat → Prop) (h : Inputs v) : v 248 ∨ v 317 ∨ v 318 ∨ ¬ v 82 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : ¬ v 248 := fun z => rejected (Or.inl z)
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inl z))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b319 : v 319 := u4x3 h.g50.c6917 (neg2 b82) b317 b318
  exact u2x2 h.g50.c6909 (neg2 b319) b248

theorem d16987 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 37 ∨ v 317 ∨ v 318 ∨ ¬ v 82 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b319 : v 319 := u4x3 h.g50.c6917 (neg2 b82) b317 b318
  exact u3x3 h.g50.c6914 (neg2 b319) (neg2 b244) b37

theorem d16988 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 40 ∨ v 317 ∨ v 318 ∨ ¬ v 82 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b319 : v 319 := u4x3 h.g50.c6917 (neg2 b82) b317 b318
  exact u3x3 h.g50.c6916 (neg2 b319) (neg2 b256) b40

theorem d16992 (v : Nat → Prop) (h : Inputs v) : v 248 ∨ ¬ v 86 ∨ v 320 ∨ v 321 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : ¬ v 248 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b322 : v 322 := u4x3 h.g50.c6942 (neg2 b86) b320 b321
  exact u2x2 h.g50.c6934 (neg2 b322) b248

theorem d16993 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 47 ∨ ¬ v 86 ∨ v 320 ∨ v 321 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b322 : v 322 := u4x3 h.g50.c6942 (neg2 b86) b320 b321
  exact u3x3 h.g50.c6940 (neg2 b322) (neg2 b252) b47

theorem d16995 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 44 ∨ ¬ v 86 ∨ v 320 ∨ v 321 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b322 : v 322 := u4x3 h.g50.c6942 (neg2 b86) b320 b321
  exact u3x3 h.g50.c6938 (neg2 b322) (neg2 b240) b44

theorem d16996 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 235 ∨ ¬ v 86 ∨ v 320 ∨ v 321 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b322 : v 322 := u4x3 h.g50.c6942 (neg2 b86) b320 b321
  exact u3x3 h.g50.c6937 (neg2 b322) (neg2 b235) b43

theorem d16997 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 45 ∨ ¬ v 86 ∨ v 320 ∨ v 321 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b322 : v 322 := u4x3 h.g50.c6942 (neg2 b86) b320 b321
  exact u3x3 h.g50.c6939 (neg2 b322) (neg2 b244) b45

theorem d16999 (v : Nat → Prop) (h : Inputs v) : v 248 ∨ ¬ v 90 ∨ v 324 ∨ v 323 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : ¬ v 248 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b325 : v 325 := u4x3 h.g50.c6967 (neg2 b90) b323 b324
  exact u2x2 h.g50.c6959 (neg2 b325) b248

theorem d17000 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 55 ∨ ¬ v 90 ∨ v 324 ∨ v 323 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b325 : v 325 := u4x3 h.g50.c6967 (neg2 b90) b323 b324
  exact u3x3 h.g50.c6965 (neg2 b325) (neg2 b252) b55

theorem d17001 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 51 ∨ ¬ v 90 ∨ v 324 ∨ v 323 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b325 : v 325 := u4x3 h.g50.c6967 (neg2 b90) b323 b324
  exact u3x3 h.g50.c6962 (neg2 b325) (neg2 b235) b51

theorem d17003 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 56 ∨ ¬ v 90 ∨ v 324 ∨ v 323 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b325 : v 325 := u4x3 h.g50.c6967 (neg2 b90) b323 b324
  exact u3x3 h.g50.c6966 (neg2 b325) (neg2 b256) b56

theorem d17004 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 52 ∨ ¬ v 90 ∨ v 324 ∨ v 323 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b325 : v 325 := u4x3 h.g50.c6967 (neg2 b90) b323 b324
  exact u3x3 h.g50.c6963 (neg2 b325) (neg2 b240) b52

theorem d17006 (v : Nat → Prop) (h : Inputs v) : v 252 ∨ ¬ v 67 ∨ v 330 ∨ v 331 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : ¬ v 252 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b332 : v 332 := u4x2 (d16330 v h) (neg2 b67) b330 b331
  exact u2x2 h.g51.c7017 (neg2 b332) b252

theorem d17007 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 15 ∨ ¬ v 67 ∨ v 330 ∨ v 331 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b332 : v 332 := u4x2 (d16330 v h) (neg2 b67) b330 b331
  exact u3x3 h.g51.c7024 (neg2 b332) (neg2 b256) b15

theorem d17008 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 7 ∨ ¬ v 67 ∨ v 330 ∨ v 331 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b332 : v 332 := u4x2 (d16330 v h) (neg2 b67) b330 b331
  exact u3x3 h.g51.c7021 (neg2 b332) (neg2 b240) b7

theorem d17010 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 9 ∨ ¬ v 67 ∨ v 330 ∨ v 331 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b332 : v 332 := u4x2 (d16330 v h) (neg2 b67) b330 b331
  exact u3x3 h.g51.c7022 (neg2 b332) (neg2 b244) b9

theorem d17011 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 230 ∨ ¬ v 67 ∨ v 330 ∨ v 331 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b332 : v 332 := u4x2 (d16330 v h) (neg2 b67) b330 b331
  exact u3x3 h.g51.c7019 (neg2 b332) (neg2 b230) b2

theorem d17013 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 71 ∨ v 335 ∨ v 336 ∨ v 333 := by
  apply Classical.byContradiction
  intro rejected
  have b180 : ¬ v 180 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b334 : v 334 := u5x2 h.g51.c7058 (neg2 b71) b333 b335 b336
  exact u2x2 h.g51.c7034 (neg2 b334) b180

theorem d17015 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 12 ∨ ¬ v 71 ∨ v 335 ∨ v 336 ∨ v 333 := by
  apply Classical.byContradiction
  intro rejected
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b334 : v 334 := u5x2 h.g51.c7058 (neg2 b71) b333 b335 b336
  exact u3x3 h.g51.c7040 (neg2 b334) (neg2 b176) b12

theorem d17016 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 158 ∨ ¬ v 71 ∨ v 335 ∨ v 336 ∨ v 333 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b334 : v 334 := u5x2 h.g51.c7058 (neg2 b71) b333 b335 b336
  exact u3x3 h.g51.c7036 (neg2 b334) (neg2 b158) b4

theorem d17020 (v : Nat → Prop) (h : Inputs v) : v 252 ∨ v 337 ∨ v 338 ∨ v 339 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : ¬ v 252 := fun z => rejected (Or.inl z)
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inl z))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  exact u2x2 h.g51.c7083 (neg2 b340) b252

theorem d17021 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 235 ∨ v 337 ∨ v 338 ∨ v 339 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  exact u3x3 h.g51.c7086 (neg2 b340) (neg2 b235) b19

theorem d17022 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 22 ∨ v 337 ∨ v 338 ∨ v 339 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  exact u3x3 h.g51.c7089 (neg2 b340) (neg2 b248) b22

theorem d17023 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 24 ∨ v 337 ∨ v 338 ∨ v 339 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  exact u3x3 h.g52.c7090 (neg2 b340) (neg2 b256) b24

theorem d17024 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 20 ∨ v 337 ∨ v 338 ∨ v 339 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  exact u3x3 h.g51.c7087 (neg2 b340) (neg2 b240) b20

theorem d17025 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 21 ∨ v 337 ∨ v 338 ∨ v 339 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  exact u3x3 h.g51.c7088 (neg2 b340) (neg2 b244) b21

theorem d17026 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 18 ∨ v 337 ∨ v 338 ∨ v 339 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  exact u3x3 h.g51.c7085 (neg2 b340) (neg2 b230) b18

theorem d17027 (v : Nat → Prop) (h : Inputs v) : v 252 ∨ ¬ v 79 ∨ v 341 ∨ v 342 ∨ v 343 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : ¬ v 252 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b344 : v 344 := u5x4 h.g52.c7124 (neg2 b79) b341 b342 b343
  exact u2x2 h.g52.c7116 (neg2 b344) b252

theorem d17028 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 235 ∨ ¬ v 79 ∨ v 341 ∨ v 342 ∨ v 343 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b344 : v 344 := u5x4 h.g52.c7124 (neg2 b79) b341 b342 b343
  exact u3x3 h.g52.c7119 (neg2 b344) (neg2 b235) b27

theorem d17029 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 28 ∨ ¬ v 79 ∨ v 341 ∨ v 342 ∨ v 343 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b344 : v 344 := u5x4 h.g52.c7124 (neg2 b79) b341 b342 b343
  exact u3x3 h.g52.c7120 (neg2 b344) (neg2 b240) b28

theorem d17030 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 30 ∨ ¬ v 79 ∨ v 341 ∨ v 342 ∨ v 343 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b344 : v 344 := u5x4 h.g52.c7124 (neg2 b79) b341 b342 b343
  exact u3x3 h.g52.c7122 (neg2 b344) (neg2 b248) b30

theorem d17031 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 29 ∨ ¬ v 79 ∨ v 341 ∨ v 342 ∨ v 343 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b344 : v 344 := u5x4 h.g52.c7124 (neg2 b79) b341 b342 b343
  exact u3x3 h.g52.c7121 (neg2 b344) (neg2 b244) b29

theorem d17032 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 32 ∨ ¬ v 79 ∨ v 341 ∨ v 342 ∨ v 343 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b344 : v 344 := u5x4 h.g52.c7124 (neg2 b79) b341 b342 b343
  exact u3x3 h.g52.c7123 (neg2 b344) (neg2 b256) b32

theorem d17033 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 230 ∨ ¬ v 79 ∨ v 341 ∨ v 342 ∨ v 343 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b344 : v 344 := u5x4 h.g52.c7124 (neg2 b79) b341 b342 b343
  exact u3x3 h.g52.c7118 (neg2 b344) (neg2 b230) b26

theorem d17034 (v : Nat → Prop) (h : Inputs v) : v 252 ∨ ¬ v 83 ∨ v 346 ∨ v 345 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : ¬ v 252 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b347 : v 347 := u4x3 h.g52.c7149 (neg2 b83) b345 b346
  exact u2x2 h.g52.c7141 (neg2 b347) b252

theorem d17035 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 34 ∨ ¬ v 83 ∨ v 346 ∨ v 345 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b347 : v 347 := u4x3 h.g52.c7149 (neg2 b83) b345 b346
  exact u3x3 h.g52.c7143 (neg2 b347) (neg2 b230) b34

theorem d17036 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 37 ∨ ¬ v 83 ∨ v 346 ∨ v 345 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b347 : v 347 := u4x3 h.g52.c7149 (neg2 b83) b345 b346
  exact u3x3 h.g52.c7146 (neg2 b347) (neg2 b244) b37

theorem d17037 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 40 ∨ ¬ v 83 ∨ v 346 ∨ v 345 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b347 : v 347 := u4x3 h.g52.c7149 (neg2 b83) b345 b346
  exact u3x3 h.g52.c7148 (neg2 b347) (neg2 b256) b40

theorem d17039 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 235 ∨ ¬ v 83 ∨ v 346 ∨ v 345 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b347 : v 347 := u4x3 h.g52.c7149 (neg2 b83) b345 b346
  exact u3x3 h.g52.c7144 (neg2 b347) (neg2 b235) b35

theorem d17040 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 248 ∨ ¬ v 83 ∨ v 346 ∨ v 345 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b347 : v 347 := u4x3 h.g52.c7149 (neg2 b83) b345 b346
  exact u3x3 h.g52.c7147 (neg2 b347) (neg2 b248) b38

theorem d17041 (v : Nat → Prop) (h : Inputs v) : v 252 ∨ ¬ v 87 ∨ v 348 ∨ v 349 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : ¬ v 252 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b350 : v 350 := u4x3 h.g53.c7174 (neg2 b87) b348 b349
  exact u2x2 h.g52.c7166 (neg2 b350) b252

theorem d17042 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 48 ∨ ¬ v 87 ∨ v 348 ∨ v 349 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b350 : v 350 := u4x3 h.g53.c7174 (neg2 b87) b348 b349
  exact u3x3 h.g53.c7173 (neg2 b350) (neg2 b256) b48

theorem d17043 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 44 ∨ ¬ v 87 ∨ v 348 ∨ v 349 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b350 : v 350 := u4x3 h.g53.c7174 (neg2 b87) b348 b349
  exact u3x3 h.g52.c7170 (neg2 b350) (neg2 b240) b44

theorem d17044 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 235 ∨ ¬ v 87 ∨ v 348 ∨ v 349 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b350 : v 350 := u4x3 h.g53.c7174 (neg2 b87) b348 b349
  exact u3x3 h.g52.c7169 (neg2 b350) (neg2 b235) b43

theorem d17045 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 45 ∨ ¬ v 87 ∨ v 348 ∨ v 349 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b350 : v 350 := u4x3 h.g53.c7174 (neg2 b87) b348 b349
  exact u3x3 h.g52.c7171 (neg2 b350) (neg2 b244) b45

theorem d17047 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 230 ∨ ¬ v 87 ∨ v 348 ∨ v 349 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b350 : v 350 := u4x3 h.g53.c7174 (neg2 b87) b348 b349
  exact u3x3 h.g52.c7168 (neg2 b350) (neg2 b230) b42

theorem d17048 (v : Nat → Prop) (h : Inputs v) : v 252 ∨ ¬ v 91 ∨ v 351 ∨ v 352 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : ¬ v 252 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b353 : v 353 := u4x3 h.g53.c7199 (neg2 b91) b351 b352
  exact u2x2 h.g53.c7191 (neg2 b353) b252

theorem d17049 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 51 ∨ ¬ v 91 ∨ v 351 ∨ v 352 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b353 : v 353 := u4x3 h.g53.c7199 (neg2 b91) b351 b352
  exact u3x3 h.g53.c7194 (neg2 b353) (neg2 b235) b51

theorem d17050 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 244 ∨ ¬ v 91 ∨ v 351 ∨ v 352 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b353 : v 353 := u4x3 h.g53.c7199 (neg2 b91) b351 b352
  exact u3x3 h.g53.c7196 (neg2 b353) (neg2 b244) b53

theorem d17052 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 52 ∨ ¬ v 91 ∨ v 351 ∨ v 352 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b353 : v 353 := u4x3 h.g53.c7199 (neg2 b91) b351 b352
  exact u3x3 h.g53.c7195 (neg2 b353) (neg2 b240) b52

theorem d17055 (v : Nat → Prop) (h : Inputs v) : v 256 ∨ ¬ v 68 ∨ v 359 ∨ v 358 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : ¬ v 256 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b360 : v 360 := u4x2 (d16334 v h) (neg2 b68) b359 b358
  exact u2x2 h.g53.c7249 (neg2 b360) b256

theorem d17059 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 9 ∨ ¬ v 68 ∨ v 359 ∨ v 358 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b360 : v 360 := u4x2 (d16334 v h) (neg2 b68) b359 b358
  exact u3x3 h.g53.c7254 (neg2 b360) (neg2 b244) b9

theorem d17060 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 11 ∨ ¬ v 68 ∨ v 359 ∨ v 358 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b360 : v 360 := u4x2 (d16334 v h) (neg2 b68) b359 b358
  exact u3x3 h.g53.c7255 (neg2 b360) (neg2 b248) b11

theorem d17062 (v : Nat → Prop) (h : Inputs v) : v 184 ∨ ¬ v 72 ∨ v 364 ∨ v 363 ∨ v 361 := by
  apply Classical.byContradiction
  intro rejected
  have b184 : ¬ v 184 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b362 : v 362 := u5x2 h.g54.c7290 (neg2 b72) b361 b363 b364
  exact u2x2 h.g54.c7266 (neg2 b362) b184

theorem d17066 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 158 ∨ ¬ v 72 ∨ v 364 ∨ v 363 ∨ v 361 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b362 : v 362 := u5x2 h.g54.c7290 (neg2 b72) b361 b363 b364
  exact u3x3 h.g54.c7268 (neg2 b362) (neg2 b158) b4

theorem d17069 (v : Nat → Prop) (h : Inputs v) : v 256 ∨ v 367 ∨ v 365 ∨ ¬ v 76 ∨ v 366 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : ¬ v 256 := fun z => rejected (Or.inl z)
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inl z))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b368 : v 368 := u5x4 h.g54.c7323 (neg2 b76) b365 b366 b367
  exact u2x2 h.g54.c7315 (neg2 b368) b256

theorem d17070 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 23 ∨ v 367 ∨ v 365 ∨ ¬ v 76 ∨ v 366 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b368 : v 368 := u5x4 h.g54.c7323 (neg2 b76) b365 b366 b367
  exact u3x3 h.g54.c7322 (neg2 b368) (neg2 b252) b23

theorem d17071 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 20 ∨ v 367 ∨ v 365 ∨ ¬ v 76 ∨ v 366 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b368 : v 368 := u5x4 h.g54.c7323 (neg2 b76) b365 b366 b367
  exact u3x3 h.g54.c7319 (neg2 b368) (neg2 b240) b20

theorem d17073 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 21 ∨ v 367 ∨ v 365 ∨ ¬ v 76 ∨ v 366 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b368 : v 368 := u5x4 h.g54.c7323 (neg2 b76) b365 b366 b367
  exact u3x3 h.g54.c7320 (neg2 b368) (neg2 b244) b21

theorem d17074 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 22 ∨ v 367 ∨ v 365 ∨ ¬ v 76 ∨ v 366 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b368 : v 368 := u5x4 h.g54.c7323 (neg2 b76) b365 b366 b367
  exact u3x3 h.g54.c7321 (neg2 b368) (neg2 b248) b22

theorem d17075 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 18 ∨ v 367 ∨ v 365 ∨ ¬ v 76 ∨ v 366 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b368 : v 368 := u5x4 h.g54.c7323 (neg2 b76) b365 b366 b367
  exact u3x3 h.g54.c7317 (neg2 b368) (neg2 b230) b18

theorem d17076 (v : Nat → Prop) (h : Inputs v) : v 256 ∨ v 371 ∨ v 369 ∨ ¬ v 80 ∨ v 370 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : ¬ v 256 := fun z => rejected (Or.inl z)
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inl z))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b372 : v 372 := u5x4 h.g55.c7356 (neg2 b80) b369 b370 b371
  exact u2x2 h.g54.c7348 (neg2 b372) b256

theorem d17077 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 31 ∨ v 371 ∨ v 369 ∨ ¬ v 80 ∨ v 370 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b372 : v 372 := u5x4 h.g55.c7356 (neg2 b80) b369 b370 b371
  exact u3x3 h.g55.c7355 (neg2 b372) (neg2 b252) b31

end Cached8101.EightSquare
