import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup46

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d21984 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 79 ∨ ¬ v 37 ∨ ¬ v 21 ∨ v 4 ∨ v 42 ∨ v 80 ∨ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b85 : ¬ v 85 := u5x1 h.g18.c2357 b44 b78 b79 b80
  have b72 : v 72 := u9x1 (d21980 v h) b79 b44 (neg2 b37) b4 b42 b80 b3 b34
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  exact u6x6 (d21463 v h) (neg2 b72) b157 b154 b34 (neg2 b21) b3

theorem d21985 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 72 ∨ ¬ v 44 ∨ v 50 ∨ v 79 ∨ ¬ v 37 ∨ v 42 ∨ v 80 ∨ v 69 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b54 : v 54 := u5x2 h.g19.c2511 b50 b69 b71 b72
  have b53 : ¬ v 53 := u4x2 h.g7.c667 (neg2 b37) (neg2 b38) (neg2 b54)
  have b52 : ¬ v 52 := u4x2 h.g8.c720 (neg2 b44) (neg2 b46) (neg2 b54)
  exact u5x5 h.g20.c2709 b52 b53 b78 b79 b80

theorem d21986 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 8 ∨ ¬ v 37 ∨ v 189 ∨ ¬ v 7 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : v 68 := u7x1 (d21981 v h) (neg2 b6) (neg2 b8) (neg2 b37) b189 (neg2 b7) b3
  exact u2x2 (d16350 v h) (neg2 b68) (neg2 b116)

theorem d21987 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 189 ∨ ¬ v 7 ∨ v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b21 : v 21 := u8x0 (d21979 v h) (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b41 : v 41 := u5x0 (d21971 v h) b80 b3 b34 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u10x0 (d21983 v h) (neg2 b8) b189 b9 b29 (neg2 b7) (neg2 b2) b86 b3 (neg2 b26)
  have b50 : ¬ v 50 := u5x0 (d21624 v h) b79 (neg2 b2) b80 (neg2 b21)
  have b44 : v 44 := u9x0 (d21984 v h) b79 (neg2 b37) (neg2 b21) b4 b42 b80 b3 b34
  have b71 : ¬ v 71 := u6x0 (d21986 v h) (neg2 b8) (neg2 b37) b189 (neg2 b7) b3
  have b72 : v 72 := u10x1 (d21985 v h) b71 (neg2 b44) b50 b79 (neg2 b37) b42 b80 b69 b34
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b6 : v 6 := u5x0 h.g10.c1121 b73 (neg2 b70) b75 (neg2 b72)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  exact u4x4 (d19535 v h) b5 b35 b189 b153

theorem d21988 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 116 ∨ v 72 ∨ v 44 ∨ v 189 ∨ ¬ v 7 ∨ v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b41 : v 41 := u5x0 (d21971 v h) b80 b3 b34 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b21 : v 21 := u8x0 (d21979 v h) (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b79 : v 79 := u9x1 (d21984 v h) b44 (neg2 b37) (neg2 b21) b4 b42 b80 b3 b34
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : ¬ v 8 := u9x0 (d21987 v h) b189 (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b46)
  have b27 : v 27 := u5x0 h.g15.c1755 b29 b30 (neg2 b79) b76
  have b47 : v 47 := u5x3 h.g18.c2390 b44 b45 b78 b80
  have b39 : ¬ v 39 := u11x5 (d21973 v h) b45 b44 b8 b72 (neg2 b84) b4 b42 b80 b3 b34
  have b85 : v 85 := u14x11 (d21958 v h) b45 b130 b238 b202 b44 (neg2 b77) b29 b86 b28 b237 b201 b80 b129
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b13 : v 13 := u4x0 (d19536 v h) b39 b189 b153
  have b111 : v 111 := u5x3 (d17371 v h) (neg2 b85) b44 b110 b112
  have b11 : ¬ v 11 := u4x0 h.g1.c138 (neg2 b13) (neg2 b46) (neg2 b47)
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  exact u4x4 (d7889 v h) b75 b76 b11 b5

theorem d21989 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 44 ∨ v 8 ∨ v 4 ∨ v 112 ∨ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  have b154 : v 154 := u5x2 (d21960 v h) (neg2 b71) b4 b3 b34
  have b85 : ¬ v 85 := u5x0 (d17371 v h) b44 b110 b111 b112
  exact u2x2 h.g25.c3458 (neg2 b154) b85

theorem d21990 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 44 ∨ v 189 ∨ ¬ v 7 ∨ v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : ¬ v 8 := u9x0 (d21987 v h) b189 (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b71 : ¬ v 71 := u7x0 (d21989 v h) b44 b8 b4 b112 b3 b34
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b41 : v 41 := u5x0 (d21971 v h) b80 b3 b34 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b21 : v 21 := u8x0 (d21979 v h) (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b79 : v 79 := u9x1 (d21984 v h) b44 (neg2 b37) (neg2 b21) b4 b42 b80 b3 b34
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b116 : ¬ v 116 := u12x1 (d21988 v h) b71 b72 b44 b189 (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b46)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b27 : v 27 := u5x4 (d14985 v h) b30 (neg2 b79) b22 (neg2 b77)
  have b85 : v 85 := u14x11 (d21958 v h) b45 b130 b238 b202 b44 (neg2 b77) b29 b86 b28 b237 b201 b80 b129
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b76 : ¬ v 76 := u8x0 (d21295 v h) (neg2 b77) b174 b210 b246 b138 b30 b22
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b111 : v 111 := u5x3 (d17371 v h) (neg2 b85) b44 b110 b112
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  exact u4x4 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36) (neg2 b38)

theorem d21991 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 189 ∨ ¬ v 7 ∨ v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : ¬ v 8 := u9x0 (d21987 v h) b189 (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b21 : v 21 := u8x0 (d21979 v h) (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b41 : v 41 := u5x0 (d21971 v h) b80 b3 b34 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b79 : v 79 := u9x1 (d21984 v h) b44 (neg2 b37) (neg2 b21) b4 b42 b80 b3 b34
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b6 : v 6 := u6x0 (d21982 v h) (neg2 b79) (neg2 b7) (neg2 b2) b3 (neg2 b26)
  have b72 : v 72 := u10x0 (d21990 v h) b44 b189 (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b239 : ¬ v 239 := u3x0 h.g32.c4014 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b27 : v 27 := u5x0 h.g38.c4826 b35 b168 b204 b240
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d21992 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 72 ∨ ¬ v 44 ∨ v 8 ∨ v 189 ∨ ¬ v 21 ∨ v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b41 : v 41 := u5x0 (d21971 v h) b80 b3 b34 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b50 : ¬ v 50 := u5x0 (d21624 v h) b79 (neg2 b2) b80 (neg2 b21)
  have b58 : ¬ v 58 := u5x0 (d21458 v h) b80 (neg2 b2) b79 (neg2 b21)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b71 : v 71 := u10x0 (d21985 v h) b72 (neg2 b44) b50 b79 (neg2 b37) b42 b80 b69 b34
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  have b154 : v 154 := u5x2 (d21960 v h) (neg2 b71) b4 b3 b34
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b89 : ¬ v 89 := u4x0 (d19433 v h) (neg2 b154) (neg2 b26) (neg2 b25)
  have b81 : ¬ v 81 := u3x1 h.g25.c3463 (neg2 b154) b34
  have b93 : ¬ v 93 := u3x1 h.g25.c3465 (neg2 b154) b58
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b16 : ¬ v 16 := u9x0 (d21315 v h) (neg2 b5) b182 b254 b218 b189 b68 b3 (neg2 b6)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b219 : ¬ v 219 := u3x0 h.g30.c3882 (neg2 b71) b16
  have b255 : ¬ v 255 := u3x0 h.g33.c4114 (neg2 b71) b16
  have b147 : ¬ v 147 := u3x0 h.g25.c3418 (neg2 b71) b16
  have b220 : ¬ v 220 := u4x1 (d17264 v h) b89 b218 b219
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d21993 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 116 ∨ ¬ v 79 ∨ v 72 ∨ ¬ v 44 ∨ v 189 ∨ ¬ v 21 ∨ ¬ v 7 ∨ ¬ v 2 ∨ ¬ v 41 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b6 : v 6 := u6x0 (d21982 v h) (neg2 b79) (neg2 b7) (neg2 b2) b3 (neg2 b26)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c132 (neg2 b7) (neg2 b44) (neg2 b46)
  have b27 : v 27 := u9x6 (d14977 v h) (neg2 b46) (neg2 b44) (neg2 b79) b73 b22 (neg2 b7) (neg2 b41) (neg2 b25)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b67 : ¬ v 67 := u4x1 (d7892 v h) b76 b11 b5
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  exact u5x5 h.g10.c1093 b3 b10 (neg2 b70) b67 b68

theorem d21994 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 79 ∨ v 72 ∨ ¬ v 44 ∨ v 8 ∨ v 189 ∨ ¬ v 21 ∨ ¬ v 7 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b6 : v 6 := u6x0 (d21982 v h) (neg2 b79) (neg2 b7) (neg2 b2) b3 (neg2 b26)
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b41 : v 41 := u5x0 (d21971 v h) b80 b3 b34 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b71 : v 71 := u13x0 (d21993 v h) (neg2 b116) (neg2 b79) b72 (neg2 b44) b189 (neg2 b21) (neg2 b7) (neg2 b2) (neg2 b41) b3 b34 (neg2 b26)
  have b10 : v 10 := u5x1 h.g12.c1258 b8 (neg2 b70) (neg2 b71) b80
  have b19 : ¬ v 19 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b21)
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b74 : v 74 := u5x2 h.g15.c1710 b27 (neg2 b77) (neg2 b79) b76
  have b196 : v 196 := u9x5 (d21259 v h) b35 b161 b197 (neg2 b77) (neg2 b84) b160 b27 b17
  exact u3x3 h.g28.c3734 (neg2 b196) (neg2 b74) b19

theorem d21995 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 189 ∨ ¬ v 7 ∨ v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b44 : v 44 := u9x0 (d21991 v h) b189 (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b8 : ¬ v 8 := u9x0 (d21987 v h) b189 (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b21 : v 21 := u8x0 (d21979 v h) (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b41 : v 41 := u5x0 (d21971 v h) b80 b3 b34 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b79 : v 79 := u12x0 (d21992 v h) b72 (neg2 b44) b8 b189 (neg2 b21) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b116 : ¬ v 116 := u13x0 (d21994 v h) (neg2 b79) b72 (neg2 b44) b8 b189 (neg2 b21) (neg2 b7) (neg2 b2) b80 b3 b34 (neg2 b26)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b11 : ¬ v 11 := u4x1 h.g1.c132 (neg2 b7) (neg2 b44) (neg2 b46)
  have b27 : v 27 := u9x6 (d14977 v h) (neg2 b46) (neg2 b44) (neg2 b79) b73 b22 (neg2 b7) (neg2 b41) (neg2 b25)
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b76 : ¬ v 76 := u8x0 (d21295 v h) (neg2 b77) b174 b210 b246 b138 b30 b22
  exact u4x4 (d7889 v h) b75 b76 b11 b5

theorem d21996 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 143 ∨ v 27 ∨ v 250 ∨ v 214 ∨ v 75 ∨ ¬ v 77 ∨ v 23 ∨ v 189 ∨ v 29 ∨ ¬ v 2 ∨ v 178 ∨ v 142 ∨ v 153 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b76 : v 76 := u5x4 h.g15.c1752 b27 b29 b30 b75
  have b32 : v 32 := u5x4 h.g15.c1754 b27 b29 b30 b75
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b31 : ¬ v 31 := u6x1 (d18840 v h) (neg2 b32) (neg2 b26) (neg2 b2) b189 b153
  have b180 : v 180 := u9x4 (d19637 v h) b31 b143 b215 b251 b250 b214 (neg2 b77) b142
  exact u5x5 (d17203 v h) (neg2 b77) b31 (neg2 b180) b178 b179

theorem d21997 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 7 ∨ v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b21 : v 21 := u8x0 (d21979 v h) (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b41 : v 41 := u5x0 (d21971 v h) b80 b3 b34 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b8 : ¬ v 8 := u9x0 (d21987 v h) b189 (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b44 : v 44 := u9x0 (d21991 v h) b189 (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b72 : v 72 := u9x0 (d21995 v h) b189 (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b239 : ¬ v 239 := u3x0 h.g32.c4014 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b107 : ¬ v 107 := u6x0 (d20799 v h) b116 b17 b153 b189 (neg2 b2)
  have b154 : v 154 := u6x2 (d21463 v h) (neg2 b72) b157 b34 (neg2 b21) b3
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b89 : ¬ v 89 := u4x0 (d19433 v h) (neg2 b154) (neg2 b26) (neg2 b25)
  have b6 : v 6 := u5x0 h.g10.c1121 b73 (neg2 b70) b75 (neg2 b72)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 (d16810 v h) (neg2 b106) b101
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b84 : ¬ v 84 := u9x4 (d21259 v h) b35 b161 b197 (neg2 b77) b196 b160 b27 b17
  have b79 : ¬ v 79 := u11x8 (d20232 v h) b28 (neg2 b77) b131 b239 b203 b237 b129 b201 b27 b43
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b58 : ¬ v 58 := u5x0 (d21458 v h) b80 (neg2 b2) b79 (neg2 b21)
  have b93 : ¬ v 93 := u3x1 h.g25.c3465 (neg2 b154) b58
  have b30 : v 30 := u15x0 (d21996 v h) b143 b27 b250 b214 b75 (neg2 b77) b23 b189 b29 (neg2 b2) b178 b142 b153 (neg2 b26)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b76 : v 76 := u5x4 h.g18.c2294 b43 (neg2 b85) b46 b75
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b216 : ¬ v 216 := u4x1 (d17256 v h) b89 b214 b215
  have b252 : ¬ v 252 := u4x1 (d17304 v h) b93 b251 b250
  have b346 : ¬ v 346 := u2x0 h.g52.c7133 b216
  exact u4x4 (d17034 v h) b252 (neg2 b83) b346 b345

theorem d21998 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 44 ∨ ¬ v 6 ∨ ¬ v 308 ∨ v 168 ∨ ¬ v 163 ∨ v 275 ∨ v 29 ∨ v 20 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b204 : ¬ v 204 := u5x3 h.g39.c5037 b20 b127 b44 b235
  have b199 : v 199 := u5x3 h.g39.c5034 b20 b127 b44 b235
  have b37 : v 37 := u5x1 h.g41.c5396 b29 b168 b204 (neg2 b244)
  have b35 : v 35 := u5x1 (d14561 v h) (neg2 b199) b5 b274 b153
  exact u4x4 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35) (neg2 b37)

theorem d21999 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 71 ∨ v 338 ∨ v 27 ∨ v 44 ∨ ¬ v 248 ∨ ¬ v 189 ∨ v 29 ∨ ¬ v 21 ∨ v 42 ∨ ¬ v 41 ∨ v 80 ∨ v 69 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b337 : ¬ v 337 := u1x0 (d21928 v h) 
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b33 : ¬ v 33 := u4x0 h.g7.c621 (neg2 b38) (neg2 b41) (neg2 b46)
  have b76 : ¬ v 76 := u4x2 (d17918 v h) b33 (neg2 b189) b17
  have b79 : ¬ v 79 := u5x3 h.g15.c1755 b27 b29 b30 b76
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b22 : v 22 := u6x1 (d17022 v h) (neg2 b248) b337 b338 b339 (neg2 b75)
  exact u4x4 h.g5.c443 (neg2 b21) (neg2 b22) (neg2 b45) (neg2 b46)

theorem d22000 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 7 ∨ v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b365 : ¬ v 365 := u1x0 (d21929 v h) 
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b189 : v 189 := u8x0 (d21997 v h) (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b367 : ¬ v 367 := u3x0 h.g54.c7308 (neg2 b189) b17
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b21 : v 21 := u8x0 (d21979 v h) (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b41 : v 41 := u5x0 (d21971 v h) b80 b3 b34 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b5 : v 5 := u10x0 (d21998 v h) b44 (neg2 b6) (neg2 b308) b168 (neg2 b163) b275 b29 b20 b153
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b71 : ¬ v 71 := u7x0 (d21989 v h) b44 b8 b4 b112 b3 b34
  have b72 : v 72 := u14x0 (d21999 v h) b71 b338 b27 b44 (neg2 b248) (neg2 b189) b29 (neg2 b21) b42 (neg2 b41) b80 b69 b34
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b33 : v 33 := u4x1 (d19447 v h) (neg2 b72) (neg2 b189) b3
  have b364 : v 364 := u6x3 (d17066 v h) b4 (neg2 b158) (neg2 b72) b363 b361
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b12 : v 12 := u3x2 h.g54.c7288 (neg2 b364) (neg2 b248)
  have b22 : v 22 := u6x1 (d17074 v h) (neg2 b248) b367 b365 (neg2 b76) b366
  exact u4x4 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b21) (neg2 b22)

theorem d22001 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 44 ∨ ¬ v 248 ∨ ¬ v 163 ∨ v 335 ∨ v 363 ∨ v 275 ∨ ¬ v 7 ∨ v 4 ∨ v 42 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b11 : v 11 := u4x3 (d16913 v h) b274 b275 (neg2 b248)
  have b12 : ¬ v 12 := u4x3 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8)
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  have b364 : ¬ v 364 := u3x0 h.g54.c7288 (neg2 b248) b12
  have b336 : ¬ v 336 := u3x0 h.g51.c7056 (neg2 b248) b12
  have b72 : ¬ v 72 := u6x2 (d17066 v h) b4 (neg2 b158) b364 b363 b361
  have b71 : ¬ v 71 := u6x2 (d17016 v h) b4 (neg2 b158) b335 b336 b333
  exact u5x5 h.g17.c2186 b42 b69 b46 b71 b72

theorem d22002 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 72 ∨ ¬ v 189 ∨ v 42 ∨ ¬ v 41 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b33 : ¬ v 33 := u4x2 (d11564 v h) (neg2 b57) b73 (neg2 b25)
  have b71 : ¬ v 71 := u4x0 (d21491 v h) b33 (neg2 b189) b3
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b62 : v 62 := u5x2 h.g20.c2836 b58 b69 b71 b72
  exact u4x4 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57) (neg2 b62)

theorem d22003 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 201 ∨ ¬ v 248 ∨ v 168 ∨ ¬ v 21 ∨ ¬ v 7 ∨ ¬ v 2 ∨ v 80 ∨ v 129 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b79 : v 79 := u5x3 (d21458 v h) (neg2 b58) b80 (neg2 b2) (neg2 b21)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b61 : ¬ v 61 := u3x1 (d20406 v h) (neg2 b58) (neg2 b21)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b95 : ¬ v 95 := u5x3 h.g21.c3037 b60 b61 b78 b80
  have b63 : v 63 := u5x3 h.g21.c3040 b60 b61 b78 b80
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b23 : ¬ v 23 := u3x1 (d20418 v h) (neg2 b58) (neg2 b63)
  have b247 : v 247 := u4x3 (d17297 v h) b93 (neg2 b248) b246
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b96 : v 96 := u2x1 h.g32.c4062 (neg2 b247)
  have b131 : ¬ v 131 := u3x0 h.g24.c3323 (neg2 b96) b60
  have b203 : ¬ v 203 := u3x0 h.g29.c3787 (neg2 b96) b60
  have b132 : ¬ v 132 := u6x5 (d17123 v h) (neg2 b77) b28 b131 b130 b129
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  exact u5x5 h.g41.c5343 b29 b132 b168 b204 b61

theorem d22004 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b41 : v 41 := u5x0 (d21971 v h) b80 b3 b34 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b21 : v 21 := u8x0 (d21979 v h) (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b189 : v 189 := u8x0 (d21997 v h) (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b44 : v 44 := u8x0 (d22000 v h) (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b8 : ¬ v 8 := u11x0 (d22001 v h) (neg2 b44) (neg2 b248) (neg2 b163) b335 b363 b275 (neg2 b7) b4 b42 b3
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b58 : ¬ v 58 := u10x0 (d22003 v h) b201 (neg2 b248) b168 (neg2 b21) (neg2 b7) (neg2 b2) b80 b129 (neg2 b26)
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b72 : v 72 := u6x1 (d22002 v h) b58 (neg2 b189) b42 (neg2 b41) b3
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b33 : v 33 := u4x1 (d19447 v h) (neg2 b72) (neg2 b189) b3
  exact u4x4 (d11564 v h) (neg2 b57) b73 (neg2 b33) (neg2 b25)

theorem d22005 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 189 ∨ v 7 ∨ ¬ v 2 ∨ v 80 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b20 : v 20 := u5x0 h.g13.c1496 b21 b78 b23 b80
  have b38 : ¬ v 38 := u9x1 (d21967 v h) b21 (neg2 b36) b189 b23 b67 (neg2 b2) b80 b153
  have b74 : ¬ v 74 := u6x1 (d21300 v h) b189 b153 (neg2 b20) b17 (neg2 b2)
  have b11 : v 11 := u4x0 (d19538 v h) b38 b189 b153
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b68 : v 68 := u5x4 h.g12.c1352 b17 b21 b22 b23
  have b116 : v 116 := u6x1 (d20799 v h) (neg2 b107) b17 b153 b189 (neg2 b2)
  exact u2x2 (d16350 v h) (neg2 b68) (neg2 b116)

theorem d22006 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 6 ∨ v 206 ∨ v 242 ∨ v 9 ∨ v 189 ∨ v 7 ∨ v 112 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b68 : v 68 := u9x3 (d20930 v h) b7 (neg2 b8) (neg2 b70) b3 b110 b112 b189 (neg2 b6)
  have b10 : ¬ v 10 := u6x1 (d20927 v h) (neg2 b8) (neg2 b36) b153 b189 (neg2 b6)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  exact u7x7 (d21631 v h) (neg2 b68) b172 (neg2 b70) b206 b242 b9 b10

theorem d22007 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 72 ∨ v 189 ∨ v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b7 : ¬ v 7 := u7x0 (d22004 v h) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b21 : v 21 := u6x0 (d22005 v h) b189 b7 (neg2 b2) b80 b153
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b20 : ¬ v 20 := u5x1 (d20685 v h) (neg2 b21) b153 b189 (neg2 b2)
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b8 : ¬ v 8 := u9x0 (d22006 v h) (neg2 b6) b206 b242 b9 b189 b7 b112 b3
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b41 : v 41 := u5x0 (d21971 v h) b80 b3 b34 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b87 : ¬ v 87 := u3x1 h.g22.c3181 (neg2 b111) b44
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b71 : ¬ v 71 := u7x0 (d21989 v h) b44 b8 b4 b112 b3 b34
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b46)
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b27 : v 27 := u5x4 (d14985 v h) b30 (neg2 b79) b22 (neg2 b77)
  have b47 : v 47 := u5x3 h.g18.c2390 b44 b45 b78 b80
  have b76 : ¬ v 76 := u8x0 (d21295 v h) (neg2 b77) b174 b210 b246 b138 b30 b22
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b11 : ¬ v 11 := u4x0 h.g1.c138 (neg2 b13) (neg2 b46) (neg2 b47)
  exact u4x4 (d7889 v h) b75 b76 b11 b5

theorem d22008 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 189 ∨ v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b7 : ¬ v 7 := u7x0 (d22004 v h) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b21 : v 21 := u6x0 (d22005 v h) b189 b7 (neg2 b2) b80 b153
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b20 : ¬ v 20 := u5x1 (d20685 v h) (neg2 b21) b153 b189 (neg2 b2)
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b8 : ¬ v 8 := u9x0 (d22006 v h) (neg2 b6) b206 b242 b9 b189 b7 b112 b3
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b41 : v 41 := u5x0 (d21971 v h) b80 b3 b34 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b44 : v 44 := u9x0 (d22007 v h) b72 b189 b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  exact u4x4 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b44) (neg2 b46)

theorem d22009 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b7 : ¬ v 7 := u7x0 (d22004 v h) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b21 : v 21 := u6x0 (d22005 v h) b189 b7 (neg2 b2) b80 b153
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b20 : ¬ v 20 := u5x1 (d20685 v h) (neg2 b21) b153 b189 (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b72 : v 72 := u8x0 (d22008 v h) b189 b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  exact u9x9 (d19637 v h) b31 b143 b215 b251 b180 b250 b214 (neg2 b77) b142

theorem d22010 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 248 ∨ v 338 ∨ v 339 ∨ v 311 ∨ ¬ v 266 ∨ v 275 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b337 : ¬ v 337 := u1x0 (d21928 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b11 : v 11 := u4x3 (d16913 v h) b274 b275 (neg2 b248)
  have b310 : v 310 := u9x1 (d21098 v h) b21 b338 (neg2 b244) b339 b311 b337 b309 b73
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  exact u3x3 h.g45.c6476 (neg2 b266) (neg2 b176) b22

theorem d22011 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b189 : v 189 := u7x0 (d22009 v h) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b7 : ¬ v 7 := u7x0 (d22004 v h) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b21 : v 21 := u8x0 (d22010 v h) (neg2 b248) b338 b339 b311 (neg2 b266) b275 (neg2 b2)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b41 : v 41 := u5x0 (d21971 v h) b80 b3 b34 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b58 : v 58 := u6x0 (d22002 v h) b72 (neg2 b189) b42 (neg2 b41) b3
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b61 : ¬ v 61 := u3x1 (d20406 v h) (neg2 b58) (neg2 b21)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b60 : v 60 := u5x0 h.g21.c3040 b61 b78 b63 b80
  have b95 : ¬ v 95 := u4x1 (d17337 v h) b57 b356 b355
  have b20 : ¬ v 20 := u3x1 (d20415 v h) (neg2 b58) (neg2 b60)
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b116 : ¬ v 116 := u5x0 (d20807 v h) b61 b95 b67 b57
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b247 : v 247 := u4x3 (d17297 v h) b93 (neg2 b248) b246
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b204 : v 204 := u5x3 h.g41.c5343 b29 b132 b168 b61
  have b96 : v 96 := u2x1 h.g32.c4062 (neg2 b247)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b36 : v 36 := u4x1 (d19566 v h) b7 (neg2 b204) b153
  have b62 : v 62 := u5x2 h.g20.c2816 b57 b61 b63 (neg2 b96)
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  exact u4x4 h.g8.c692 (neg2 b36) (neg2 b38) (neg2 b60) (neg2 b62)

theorem d22012 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b365 : ¬ v 365 := u1x0 (d21929 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b7 : ¬ v 7 := u7x0 (d22004 v h) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b189 : v 189 := u7x0 (d22009 v h) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b367 : ¬ v 367 := u3x0 h.g54.c7308 (neg2 b189) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b21 : v 21 := u8x0 (d22010 v h) (neg2 b248) b338 b339 b311 (neg2 b266) b275 (neg2 b2)
  have b72 : v 72 := u7x0 (d22011 v h) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b33 : v 33 := u4x1 (d19447 v h) (neg2 b72) (neg2 b189) b3
  have b364 : v 364 := u6x3 (d17066 v h) b4 (neg2 b158) (neg2 b72) b363 b361
  have b19 : ¬ v 19 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b21)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b12 : v 12 := u3x2 h.g54.c7288 (neg2 b364) (neg2 b248)
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b22 : ¬ v 22 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b21)
  exact u6x6 (d17074 v h) (neg2 b248) b22 b367 b365 (neg2 b76) b366

theorem d22013 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 189 ∨ ¬ v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b7 : v 7 := u6x2 (d22005 v h) b21 b189 (neg2 b2) b80 b153
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b8 : ¬ v 8 := u4x3 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4)
  exact u8x8 (d21965 v h) b21 (neg2 b4) b189 b20 b8 (neg2 b2) b80 b3

theorem d22014 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 189 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b4 : v 4 := u6x0 (d22012 v h) (neg2 b2) b80 b3 b34 (neg2 b26)
  have b21 : v 21 := u6x0 (d22013 v h) b189 (neg2 b4) (neg2 b2) b80 b3
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b20 : ¬ v 20 := u5x1 (d20685 v h) (neg2 b21) b153 b189 (neg2 b2)
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b10 : ¬ v 10 := u3x0 (d20425 v h) (neg2 b21) (neg2 b4)
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b41 : v 41 := u5x0 (d21971 v h) b80 b3 b34 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : ¬ v 8 := u4x3 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4)
  have b71 : ¬ v 71 := u5x3 h.g12.c1258 b8 b10 (neg2 b70) b80
  have b79 : v 79 := u5x3 h.g11.c1246 b8 b10 b78 b80
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b6 : v 6 := u6x0 (d21982 v h) (neg2 b79) (neg2 b7) (neg2 b2) b3 (neg2 b26)
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b27 : ¬ v 27 := u4x3 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b26)
  exact u5x5 (d14985 v h) b30 (neg2 b79) b22 (neg2 b77) b27

theorem d22015 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b4 : v 4 := u6x0 (d22012 v h) (neg2 b2) b80 b3 b34 (neg2 b26)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b21 : v 21 := u6x0 (d22013 v h) b189 (neg2 b4) (neg2 b2) b80 b3
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b10 : ¬ v 10 := u3x0 (d20425 v h) (neg2 b21) (neg2 b4)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b7 : ¬ v 7 := u7x0 (d22014 v h) b189 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b68 : v 68 := u5x4 h.g10.c1093 b3 b10 (neg2 b70) b67
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  exact u7x7 (d21631 v h) (neg2 b68) b172 (neg2 b70) b206 b242 b9 b10

theorem d22016 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b337 : ¬ v 337 := u1x0 (d21928 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b4 : v 4 := u6x0 (d22012 v h) (neg2 b2) b80 b3 b34 (neg2 b26)
  have b189 : v 189 := u6x0 (d22015 v h) (neg2 b2) b80 b3 b34 (neg2 b26)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b359 : ¬ v 359 := u2x1 (d16343 v h) (neg2 b189)
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b19 : ¬ v 19 := u3x2 (d20419 v h) (neg2 b4) (neg2 b6)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b358 : ¬ v 358 := u3x0 h.g53.c7236 (neg2 b163) b5
  have b330 : ¬ v 330 := u3x0 h.g51.c7004 (neg2 b163) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b21 : v 21 := u9x0 (d21098 v h) b310 b338 (neg2 b244) b339 b311 b337 b309 b73
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b10 : ¬ v 10 := u3x0 (d20425 v h) (neg2 b21) (neg2 b4)
  have b67 : ¬ v 67 := u5x2 (d17010 v h) (neg2 b244) b9 b330 b331
  have b68 : ¬ v 68 := u5x2 (d17059 v h) (neg2 b244) b9 b359 b358
  exact u5x5 h.g10.c1093 b3 b10 (neg2 b70) b67 b68

theorem d22017 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 21 ∨ v 2 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b189 : v 189 := u3x2 (d19729 v h) b2 b34
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : ¬ v 68 := u4x3 (d14408 v h) b9 b34 b2
  have b67 : ¬ v 67 := u5x2 (d17010 v h) (neg2 b244) b9 b330 b331
  exact u5x5 h.g12.c1328 b17 b21 b66 b67 b68

theorem d22018 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 10 ∨ v 230 ∨ v 194 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b8 : ¬ v 8 := u4x2 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b10)
  exact u7x7 (d21867 v h) b230 (neg2 b7) (neg2 b11) b194 b12 b8 b122

theorem d22019 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 10 ∨ v 230 ∨ v 194 ∨ v 122 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b7 : ¬ v 7 := u7x0 (d22018 v h) (neg2 b9) (neg2 b11) (neg2 b10) b230 b194 b122
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b14 : v 14 := u7x1 (d14020 v h) b230 (neg2 b13) b194 b12 (neg2 b11) b122
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d22020 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 49 ∨ ¬ v 50 ∨ v 2 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b189 : v 189 := u3x2 (d19729 v h) b2 b34
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : ¬ v 68 := u4x3 (d14408 v h) b9 b34 b2
  have b67 : ¬ v 67 := u5x2 (d17010 v h) (neg2 b244) b9 b330 b331
  have b21 : v 21 := u4x1 (d22017 v h) b9 b2 b34
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  exact u3x3 (d20397 v h) (neg2 b53) (neg2 b50) (neg2 b21)

theorem d22021 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 9 ∨ v 230 ∨ v 275 ∨ v 194 ∨ v 274 ∨ v 122 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b11 : v 11 := u4x3 (d16913 v h) b274 b275 (neg2 b248)
  exact u7x7 (d22019 v h) (neg2 b9) (neg2 b11) (neg2 b10) b230 b194 b122 b80

theorem d22022 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b41 : v 41 := u5x0 (d21971 v h) b80 b3 b34 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b2 : ¬ v 2 := u5x0 (d22016 v h) b80 b3 b34 (neg2 b26)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b189 : v 189 := u3x2 (d19729 v h) b2 b34
  have b194 : ¬ v 194 := u4x0 (d19503 v h) b34 b42 b2
  have b50 : v 50 := u4x0 (d19502 v h) b34 b2 b42
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b9 : v 9 := u5x0 (d22020 v h) b49 (neg2 b50) b2 b34
  have b308 : ¬ v 308 := u8x0 (d22021 v h) (neg2 b9) b230 b275 b194 b274 b122 b80
  have b4 : v 4 := u6x0 (d16969 v h) (neg2 b158) b308 b305 b307 (neg2 b70)
  have b176 : v 176 := u5x0 (d16964 v h) b308 b305 b307 (neg2 b70)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b22 : v 22 := u3x2 h.g45.c6476 (neg2 b266) (neg2 b176)
  exact u3x3 (d20426 v h) (neg2 b22) (neg2 b4) (neg2 b12)

theorem d22024 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 7 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  exact u4x4 (d19535 v h) b5 b35 b189 b153

theorem d22025 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 38 ∨ ¬ v 7 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b79 : ¬ v 79 := u6x1 (d21982 v h) b6 (neg2 b7) (neg2 b2) b3 (neg2 b26)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b116 : v 116 := u6x1 (d20799 v h) (neg2 b107) b17 b153 b189 (neg2 b2)
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b23 : ¬ v 23 := u5x1 (d21955 v h) (neg2 b24) b189 (neg2 b2) b153
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b22 : v 22 := u5x2 h.g12.c1352 b17 b21 b23 b68
  exact u4x4 h.g5.c419 (neg2 b22) (neg2 b24) (neg2 b38) (neg2 b40)

theorem d22026 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 10 ∨ ¬ v 6 ∨ ¬ v 38 ∨ v 44 ∨ ¬ v 42 ∨ v 20 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b76 : ¬ v 76 := u5x4 h.g13.c1491 b20 b21 b78 b79
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b48 : ¬ v 48 := u3x0 (d20387 v h) (neg2 b42) (neg2 b24)
  have b23 : ¬ v 23 := u5x1 (d21955 v h) (neg2 b24) b189 (neg2 b2) b153
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b45 : v 45 := u5x1 h.g18.c2386 b44 b78 b79 b48
  have b22 : ¬ v 22 := u4x0 h.g5.c419 (neg2 b24) (neg2 b38) (neg2 b40)
  have b9 : ¬ v 9 := u4x1 h.g1.c122 (neg2 b2) (neg2 b42) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b45)
  have b68 : v 68 := u5x4 h.g12.c1352 b17 b21 b22 b23
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b75 : v 75 := u5x3 h.g18.c2267 b43 b73 b46 b76
  exact u3x3 h.g23.c3212 (neg2 b115) (neg2 b75) b17

theorem d22027 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 79 ∨ v 71 ∨ v 72 ∨ ¬ v 42 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b41 : ¬ v 41 := u4x2 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b42)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b30 : v 30 := u5x2 h.g14.c1702 b27 b73 (neg2 b79) (neg2 b80)
  have b58 : v 58 := u6x0 (d21396 v h) (neg2 b30) b72 b41 b71 b3
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  exact u5x5 h.g38.c4849 b27 b35 b43 (neg2 b199) b59

theorem d22028 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 295 ∨ v 127 ∨ v 45 ∨ v 29 ∨ v 37 ∨ v 202 ∨ v 8 ∨ ¬ v 10 ∨ ¬ v 6 ∨ v 44 ∨ v 41 ∨ v 203 ∨ v 20 ∨ v 4 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b204 : v 204 := u5x3 h.g41.c5413 b29 b37 b45 b240
  have b53 : v 53 := u5x3 h.g41.c5419 b29 b37 b45 b240
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b89 : v 89 := u5x0 (d17232 v h) b203 b201 (neg2 b204) b202
  have b235 : v 235 := u5x4 h.g39.c5037 b20 b127 b44 (neg2 b204)
  have b51 : ¬ v 51 := u4x2 h.g3.c323 (neg2 b6) (neg2 b10) (neg2 b53)
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  exact u5x5 (d16952 v h) (neg2 b235) b51 (neg2 b89) b296 b295

theorem d22029 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 38 ∨ v 71 ∨ ¬ v 42 ∨ ¬ v 7 ∨ v 4 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 82 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b6 : v 6 := u8x0 (d22025 v h) (neg2 b38) (neg2 b7) b21 b189 (neg2 b2) b3 (neg2 b26)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b41 : ¬ v 41 := u4x2 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b42)
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b8 : ¬ v 8 := u6x1 (d22024 v h) (neg2 b6) (neg2 b10) (neg2 b7) b189 b153
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b79 : v 79 := u11x0 (d22026 v h) (neg2 b10) (neg2 b6) (neg2 b38) b44 (neg2 b42) b20 b21 b189 (neg2 b2) b3
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b35 : v 35 := u10x0 (d22027 v h) (neg2 b79) b71 b72 (neg2 b42) b189 (neg2 b2) (neg2 b80) b3 (neg2 b26)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b45 : ¬ v 45 := u4x3 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b135 : ¬ v 135 := u3x0 h.g24.c3345 (neg2 b80) b29
  have b134 : ¬ v 134 := u3x0 h.g24.c3337 (neg2 b79) b29
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b136 : ¬ v 136 := u4x1 (d17128 v h) b82 b135 b134
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b308 : ¬ v 308 := u17x0 (d22028 v h) b295 b127 b45 b29 b37 b202 b8 (neg2 b10) (neg2 b6) b44 b41 b203 b20 b4 b3 (neg2 b26)
  have b307 : v 307 := u6x4 (d16969 v h) b4 (neg2 b158) b308 b305 (neg2 b70)
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b204 : ¬ v 204 := u3x1 h.g48.c6814 (neg2 b307) b8
  have b57 : v 57 := u4x2 (d7986 v h) b3 b41 b194
  have b61 : v 61 := u5x4 h.g41.c5397 b29 b37 b168 b204
  have b240 : v 240 := u5x4 h.g41.c5395 b29 b37 b168 b204
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b93 : v 93 := u5x0 (d17280 v h) (neg2 b240) b239 b238 b237
  have b199 : v 199 := u5x3 h.g39.c5035 b20 b127 b44 (neg2 b240)
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  exact u4x4 (d17320 v h) b136 (neg2 b93) b299 b300

theorem d22030 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 10 ∨ ¬ v 6 ∨ ¬ v 7 ∨ v 189 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b14 : ¬ v 14 := u7x0 (d21275 v h) (neg2 b8) (neg2 b35) b189 (neg2 b7) b153 (neg2 b6)
  have b16 : v 16 := u5x4 h.g10.c1101 b3 b10 (neg2 b70) b14
  have b15 : ¬ v 15 := u4x1 h.g0.c22 (neg2 b7) (neg2 b8) (neg2 b16)
  have b40 : ¬ v 40 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b35)
  exact u4x4 (d19517 v h) b15 b40 b189 b153

theorem d22031 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 8 ∨ v 10 ∨ ¬ v 6 ∨ ¬ v 38 ∨ v 44 ∨ ¬ v 42 ∨ v 20 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b76 : ¬ v 76 := u5x4 h.g13.c1491 b20 b21 b78 b79
  have b16 : v 16 := u5x4 h.g12.c1248 b8 b10 b78 b79
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b48 : ¬ v 48 := u3x0 (d20387 v h) (neg2 b42) (neg2 b24)
  have b23 : ¬ v 23 := u5x1 (d21955 v h) (neg2 b24) b189 (neg2 b2) b153
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b45 : v 45 := u5x1 h.g18.c2386 b44 b78 b79 b48
  have b22 : ¬ v 22 := u4x0 h.g5.c419 (neg2 b24) (neg2 b38) (neg2 b40)
  have b35 : ¬ v 35 := u4x2 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b40)
  have b9 : ¬ v 9 := u4x1 h.g1.c122 (neg2 b2) (neg2 b42) (neg2 b45)
  have b68 : v 68 := u5x4 h.g12.c1352 b17 b21 b22 b23
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b75 : v 75 := u5x3 h.g18.c2267 b43 b73 b46 b76
  exact u3x3 h.g23.c3212 (neg2 b115) (neg2 b75) b17

theorem d22032 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 79 ∨ v 10 ∨ ¬ v 42 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 80 ∨ ¬ v 70 ∨ v 153 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b30 : v 30 := u5x2 h.g14.c1702 b27 b73 (neg2 b79) (neg2 b80)
  have b74 : v 74 := u5x2 h.g14.c1684 b27 b73 (neg2 b79) (neg2 b80)
  have b29 : ¬ v 29 := u6x1 (d18185 v h) (neg2 b26) b153 (neg2 b30) (neg2 b2) b189
  have b46 : ¬ v 46 := u4x3 h.g6.c543 (neg2 b26) (neg2 b30) (neg2 b42)
  have b75 : ¬ v 75 := u4x1 (d16373 v h) b21 b17 (neg2 b74)
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b134 : ¬ v 134 := u3x0 h.g24.c3337 (neg2 b79) b29
  have b76 : v 76 := u5x4 h.g18.c2267 b43 b73 b46 b75
  exact u8x8 (d12992 v h) b10 (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)

theorem d22033 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 5 ∨ v 10 ∨ v 71 ∨ v 41 ∨ v 4 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b244 : ¬ v 244 := u3x1 h.g48.c6823 (neg2 b308) b10
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b275 : v 275 := u3x2 (d16908 v h) b244 b274
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  exact u7x7 (d21934 v h) b71 (neg2 b57) (neg2 b49) b72 b58 b50 b69

theorem d22034 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 7 ∨ v 4 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b80 : v 80 := u4x0 (d22022 v h) b3 b34 (neg2 b26)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b41 : ¬ v 41 := u4x2 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : ¬ v 71 := u5x0 (d21960 v h) b4 b154 b3 b34
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b6 : v 6 := u8x0 (d22025 v h) (neg2 b38) (neg2 b7) b21 b189 (neg2 b2) b3 (neg2 b26)
  have b10 : ¬ v 10 := u13x0 (d22029 v h) (neg2 b38) b71 (neg2 b42) (neg2 b7) b4 b21 b189 (neg2 b2) (neg2 b80) b82 b3 (neg2 b26)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b8 : ¬ v 8 := u6x0 (d22030 v h) b10 (neg2 b6) (neg2 b7) b189 b3
  have b79 : v 79 := u12x0 (d22031 v h) b8 b10 (neg2 b6) (neg2 b38) b44 (neg2 b42) b20 b21 b189 (neg2 b2) b3
  have b5 : ¬ v 5 := u11x0 (d22032 v h) (neg2 b79) b10 (neg2 b42) b21 b189 (neg2 b2) (neg2 b80) (neg2 b70) b153 (neg2 b26)
  have b308 : ¬ v 308 := u8x0 (d22033 v h) b5 b10 b71 b41 b4 b3 (neg2 b26)
  have b307 : v 307 := u6x4 (d16969 v h) b4 (neg2 b158) b308 b305 (neg2 b70)
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b208 : ¬ v 208 := u3x1 h.g48.c6815 (neg2 b307) b10
  have b57 : v 57 := u4x2 (d7986 v h) b3 b41 b194
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  exact u7x7 (d21934 v h) b71 (neg2 b57) (neg2 b49) b72 b58 b50 b69

theorem d22035 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 72 ∨ ¬ v 7 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b38 : ¬ v 38 := u8x1 (d22025 v h) b6 (neg2 b7) b21 b189 (neg2 b2) b3 (neg2 b26)
  exact u5x5 h.g15.c1861 b34 b69 b38 b71 b72

theorem d22036 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 38 ∨ v 20 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 153 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b23 : ¬ v 23 := u5x1 (d21955 v h) (neg2 b24) b189 (neg2 b2) b153
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b22 : ¬ v 22 := u4x0 h.g5.c419 (neg2 b24) (neg2 b38) (neg2 b40)
  have b68 : v 68 := u5x4 h.g12.c1352 b17 b21 b22 b23
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b107 : ¬ v 107 := u6x0 (d20799 v h) b116 b17 b153 b189 (neg2 b2)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b31 : v 31 := u5x1 (d15062 v h) b23 (neg2 b74) (neg2 b80) (neg2 b77)
  have b13 : v 13 := u4x2 (d13174 v h) (neg2 b68) b23 (neg2 b74)
  exact u4x4 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26) (neg2 b31)

theorem d22037 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 79 ∨ v 71 ∨ v 41 ∨ v 168 ∨ ¬ v 6 ∨ v 72 ∨ ¬ v 10 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b30 : v 30 := u5x2 h.g14.c1702 b27 b73 (neg2 b79) (neg2 b80)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b58 : v 58 := u6x0 (d21396 v h) (neg2 b30) b72 b41 b71 b3
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  exact u5x5 h.g38.c4831 b27 b35 b168 (neg2 b199) b59

theorem d22038 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 44 ∨ v 274 ∨ v 295 ∨ v 29 ∨ ¬ v 9 ∨ v 37 ∨ v 127 ∨ v 202 ∨ ¬ v 46 ∨ v 41 ∨ v 8 ∨ ¬ v 6 ∨ ¬ v 10 ∨ v 203 ∨ v 20 ∨ v 4 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b45 : v 45 := u17x3 (d22028 v h) (neg2 b308) b295 b127 b29 b37 b202 b8 (neg2 b10) (neg2 b6) b44 b41 b203 b20 b4 b3 (neg2 b26)
  have b208 : ¬ v 208 := u5x3 h.g41.c5398 b29 b37 b168 b240
  have b11 : ¬ v 11 := u4x1 h.g1.c135 (neg2 b9) (neg2 b45) (neg2 b46)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  exact u4x4 (d16913 v h) b274 b275 (neg2 b248) b11

theorem d22039 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 274 ∨ v 295 ∨ v 29 ∨ ¬ v 9 ∨ v 43 ∨ v 37 ∨ v 127 ∨ v 202 ∨ ¬ v 46 ∨ v 41 ∨ v 8 ∨ ¬ v 6 ∨ ¬ v 10 ∨ v 42 ∨ v 203 ∨ v 20 ∨ v 4 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inl z))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b308 : ¬ v 308 := u19x0 (d22038 v h) b44 b274 b295 b29 (neg2 b9) b37 b127 b202 (neg2 b46) b41 b8 (neg2 b6) (neg2 b10) b203 b20 b4 b3 (neg2 b26)
  have b307 : v 307 := u6x4 (d16969 v h) b4 (neg2 b158) b308 b305 (neg2 b70)
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b204 : ¬ v 204 := u3x1 h.g48.c6814 (neg2 b307) b8
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b240 : v 240 := u5x4 h.g41.c5395 b29 b37 b168 b204
  have b199 : ¬ v 199 := u8x7 (d9093 v h) (neg2 b230) b43 b42 b376 b348 b320 b85
  exact u5x5 h.g39.c5035 b20 b127 b44 b199 (neg2 b240)

theorem d22040 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 72 ∨ ¬ v 10 ∨ ¬ v 7 ∨ v 4 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b6 : v 6 := u9x0 (d22035 v h) b72 (neg2 b7) b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b8 : ¬ v 8 := u6x1 (d22024 v h) (neg2 b6) (neg2 b10) (neg2 b7) b189 b153
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b42 : ¬ v 42 := u9x0 (d22034 v h) (neg2 b7) b4 b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b80 : v 80 := u4x0 (d22022 v h) b3 b34 (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : ¬ v 71 := u5x0 (d21960 v h) b4 b154 b3 b34
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b79 : v 79 := u9x0 (d22036 v h) (neg2 b38) b20 b21 b189 (neg2 b2) (neg2 b80) b153 (neg2 b26)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b5 : ¬ v 5 := u13x0 (d22037 v h) (neg2 b79) b71 b41 b168 (neg2 b6) b72 (neg2 b10) b189 (neg2 b2) (neg2 b80) b3 (neg2 b26)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b43 : ¬ v 43 := u4x2 h.g7.c632 (neg2 b35) (neg2 b38) (neg2 b46)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b135 : ¬ v 135 := u3x0 h.g24.c3345 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b134 : ¬ v 134 := u3x0 h.g24.c3337 (neg2 b79) b29
  have b136 : ¬ v 136 := u4x1 (d17128 v h) b82 b135 b134
  have b172 : ¬ v 172 := u4x2 (d17184 v h) b86 b171 b170
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b44 : v 44 := u20x0 (d22039 v h) b274 b295 b29 (neg2 b9) b43 b37 b127 b202 (neg2 b46) b41 b8 (neg2 b6) (neg2 b10) b42 b203 b20 b4 b3 (neg2 b26)
  have b11 : ¬ v 11 := u4x1 h.g1.c132 (neg2 b7) (neg2 b44) (neg2 b46)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  have b30 : v 30 := u4x0 (d7686 v h) (neg2 b79) (neg2 b80) b11
  have b27 : ¬ v 27 := u6x0 (d20922 v h) (neg2 b30) b153 (neg2 b26) (neg2 b2) b189
  have b58 : v 58 := u6x0 (d21396 v h) (neg2 b30) b72 b41 b71 b3
  have b163 : ¬ v 163 := u6x1 (d20767 v h) b27 b160 (neg2 b79) (neg2 b80) b85
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b204 : ¬ v 204 := u5x3 h.g39.c5021 b20 b127 b163 b60
  exact u5x5 h.g41.c5415 b29 b37 b45 b204 b61

theorem d22041 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 132 ∨ v 44 ∨ v 36 ∨ v 30 ∨ v 168 ∨ v 8 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b204 : v 204 := u5x3 h.g42.c5667 b30 b132 b168 (neg2 b248)
  exact u5x5 h.g39.c5010 b8 b36 b44 (neg2 b204) b230

theorem d22042 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 41 ∨ v 8 ∨ v 72 ∨ ¬ v 7 ∨ v 4 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b42 : ¬ v 42 := u9x0 (d22034 v h) (neg2 b7) b4 b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b80 : v 80 := u4x0 (d22022 v h) b3 b34 (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b79 : v 79 := u9x0 (d22036 v h) (neg2 b38) b20 b21 b189 (neg2 b2) (neg2 b80) b153 (neg2 b26)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b33 : ¬ v 33 := u4x0 h.g7.c621 (neg2 b38) (neg2 b41) (neg2 b46)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b11 : v 11 := u4x3 (d7686 v h) b30 (neg2 b79) (neg2 b80)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b36 : ¬ v 36 := u4x2 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b38)
  have b44 : ¬ v 44 := u4x2 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b46)
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b308 : ¬ v 308 := u8x0 (d22041 v h) b132 b44 b36 b30 b168 b8 b4
  have b307 : v 307 := u6x4 (d16969 v h) b4 (neg2 b158) b308 b305 (neg2 b70)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b240 : v 240 := u5x4 h.g42.c5669 b30 b132 b168 (neg2 b212)
  exact u5x5 h.g39.c5008 b8 b36 b44 b194 (neg2 b240)

theorem d22043 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 10 ∨ ¬ v 7 ∨ v 4 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b80 : v 80 := u4x0 (d22022 v h) b3 b34 (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b6 : v 6 := u9x0 (d22035 v h) b72 (neg2 b7) b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b8 : ¬ v 8 := u6x1 (d22024 v h) (neg2 b6) (neg2 b10) (neg2 b7) b189 b153
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b41 : v 41 := u11x0 (d22040 v h) b72 (neg2 b10) (neg2 b7) b4 b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b71 : v 71 := u12x0 (d22042 v h) (neg2 b41) b8 b72 (neg2 b7) b4 b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b130 : ¬ v 130 := u3x0 h.g24.c3310 (neg2 b71) b8
  have b202 : ¬ v 202 := u3x0 h.g29.c3774 (neg2 b71) b8
  have b154 : v 154 := u5x2 (d21960 v h) (neg2 b71) b4 b3 b34
  have b89 : ¬ v 89 := u4x0 (d19433 v h) (neg2 b154) (neg2 b26) (neg2 b25)
  have b81 : ¬ v 81 := u3x1 h.g25.c3463 (neg2 b154) b34
  have b204 : ¬ v 204 := u5x3 (d17232 v h) b89 b203 b201 b202
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b272 : v 272 := u4x2 (d17377 v h) b132 b271 b270
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b336 : ¬ v 336 := u3x0 h.g51.c7054 (neg2 b240) b8
  have b307 : v 307 := u6x4 (d16969 v h) b4 (neg2 b158) b308 b305 (neg2 b70)
  have b335 : v 335 := u6x3 (d17016 v h) b4 (neg2 b158) (neg2 b71) b336 b333
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  exact u3x3 h.g51.c7048 (neg2 b335) (neg2 b212) b12

theorem d22044 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 7 ∨ v 4 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b80 : v 80 := u4x0 (d22022 v h) b3 b34 (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b72 : v 72 := u10x0 (d22043 v h) (neg2 b10) (neg2 b7) b4 b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b107 : ¬ v 107 := u6x0 (d20799 v h) b116 b17 b153 b189 (neg2 b2)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b6 : v 6 := u5x0 h.g10.c1121 b73 (neg2 b70) b75 (neg2 b72)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b8 : ¬ v 8 := u6x1 (d22024 v h) (neg2 b6) (neg2 b10) (neg2 b7) b189 b153
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b68 : v 68 := u5x4 h.g12.c1337 b17 b21 (neg2 b74) b67
  have b24 : v 24 := u5x4 h.g12.c1339 b17 b21 (neg2 b74) b67
  have b89 : ¬ v 89 := u4x0 (d19433 v h) (neg2 b154) (neg2 b26) (neg2 b25)
  have b81 : ¬ v 81 := u3x1 h.g25.c3463 (neg2 b154) b34
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b23 : ¬ v 23 := u5x1 (d21955 v h) (neg2 b24) b189 (neg2 b2) b153
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b13 : v 13 := u4x2 (d13174 v h) (neg2 b68) b23 (neg2 b74)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b77 : ¬ v 77 := u5x4 (d15062 v h) b23 b31 (neg2 b74) (neg2 b80)
  have b216 : ¬ v 216 := u4x1 (d17256 v h) b89 b214 b215
  have b79 : v 79 := u5x3 h.g11.c1193 b8 b77 b78 (neg2 b72)
  have b346 : ¬ v 346 := u2x0 h.g52.c7133 b216
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b252 : v 252 := u4x0 (d17034 v h) (neg2 b83) b346 b345
  have b204 : ¬ v 204 := u5x3 (d17232 v h) b89 b203 b201 b202
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  exact u5x5 h.g43.c5992 b31 b132 b168 b204 (neg2 b252)

theorem d22045 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 79 ∨ v 41 ∨ v 71 ∨ v 10 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b5 : v 5 := u8x1 (d22033 v h) (neg2 b308) b10 b71 b41 b4 b3 (neg2 b26)
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b30 : v 30 := u5x2 h.g14.c1702 b27 b73 (neg2 b79) (neg2 b80)
  have b54 : v 54 := u5x2 h.g19.c2511 b50 b69 b71 b72
  exact u4x4 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49) (neg2 b54)

theorem d22046 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 7 ∨ v 4 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b10 : ¬ v 10 := u9x0 (d22044 v h) (neg2 b7) b4 b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b6 : v 6 := u9x0 (d22035 v h) b72 (neg2 b7) b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b8 : ¬ v 8 := u6x0 (d22030 v h) b10 (neg2 b6) (neg2 b7) b189 b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b80 : v 80 := u4x0 (d22022 v h) b3 b34 (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b41 : ¬ v 41 := u12x1 (d22042 v h) b71 b8 b72 (neg2 b7) b4 b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b79 : v 79 := u9x0 (d22036 v h) (neg2 b38) b20 b21 b189 (neg2 b2) (neg2 b80) b153 (neg2 b26)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b308 : ¬ v 308 := u10x0 (d22045 v h) (neg2 b79) b41 b71 b10 b4 (neg2 b2) (neg2 b80) b3 (neg2 b26)
  have b307 : v 307 := u6x4 (d16969 v h) b4 (neg2 b158) b308 b305 (neg2 b70)
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b204 : ¬ v 204 := u3x1 h.g48.c6814 (neg2 b307) b8
  have b208 : ¬ v 208 := u3x1 h.g48.c6815 (neg2 b307) b10
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b57 : v 57 := u4x2 (d7986 v h) b3 b41 b194
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b290 : ¬ v 290 := u2x0 h.g47.c6669 b208
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b81 : ¬ v 81 := u5x2 (d16937 v h) (neg2 b230) b34 b289 b290
  have b30 : ¬ v 30 := u6x1 (d21396 v h) b58 b72 b41 b71 b3
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b27 : v 27 := u5x0 h.g14.c1702 b73 b30 (neg2 b79) (neg2 b80)
  have b29 : v 29 := u5x0 h.g41.c5342 b132 b168 b204 (neg2 b244)
  exact u5x5 (d21238 v h) (neg2 b29) (neg2 b27) (neg2 b26) b17 (neg2 b2)

theorem d22047 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 4 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b10 : ¬ v 10 := u9x0 (d22044 v h) (neg2 b7) b4 b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b71 : v 71 := u9x0 (d22046 v h) (neg2 b7) b4 b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b68 : v 68 := u5x4 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  exact u2x2 (d16350 v h) (neg2 b68) (neg2 b116)

theorem d22048 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ v 7 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u6x5 (d20927 v h) (neg2 b8) (neg2 b10) (neg2 b36) b153 b189
  have b37 : ¬ v 37 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b20 : ¬ v 20 := u5x2 (d21289 v h) b3 b6 b17 (neg2 b2)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b116 : v 116 := u6x1 (d20799 v h) (neg2 b107) b17 b153 b189 (neg2 b2)
  have b76 : ¬ v 76 := u5x4 h.g13.c1494 b20 b21 b78 (neg2 b75)
  have b24 : v 24 := u5x4 h.g13.c1495 b20 b21 b78 (neg2 b75)
  have b74 : ¬ v 74 := u4x3 (d16373 v h) b21 (neg2 b75) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b66 : v 66 := u5x3 (d16877 v h) b74 b21 b68 b17
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  exact u4x4 (d7915 v h) (neg2 b66) b13 b7 b15

theorem d22049 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 38 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b20 : ¬ v 20 := u5x2 (d21289 v h) b3 b6 b17 (neg2 b2)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b79 : v 79 := u9x0 (d22036 v h) (neg2 b38) b20 b21 b189 (neg2 b2) (neg2 b80) b153 (neg2 b26)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b116 : v 116 := u6x1 (d20799 v h) (neg2 b107) b17 b153 b189 (neg2 b2)
  have b24 : v 24 := u5x4 h.g13.c1495 b20 b21 b78 (neg2 b75)
  have b74 : ¬ v 74 := u4x3 (d16373 v h) b21 (neg2 b75) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b32 : ¬ v 32 := u3x1 (d20404 v h) (neg2 b24) (neg2 b26)
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b66 : v 66 := u5x3 (d16877 v h) b74 b21 b68 b17
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  exact u5x5 (d16815 v h) b219 b15 (neg2 b66) b183 b255

theorem d22050 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 38 ∨ v 7 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 153 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u9x2 (d22036 v h) b79 (neg2 b38) b21 b189 (neg2 b2) (neg2 b80) b153 (neg2 b26)
  have b112 : v 112 := u4x3 (d17369 v h) b7 b110 b111
  have b68 : ¬ v 68 := u3x1 (d21888 v h) b7 b111
  have b22 : ¬ v 22 := u4x1 h.g5.c412 (neg2 b20) (neg2 b36) (neg2 b38)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : ¬ v 75 := u5x3 h.g12.c1349 b17 b21 b22 b68
  exact u2x2 h.g22.c3143 (neg2 b107) b75

theorem d22051 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 79 ∨ ¬ v 6 ∨ v 275 ∨ ¬ v 10 ∨ v 7 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 153 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b67 : ¬ v 67 := u4x0 (d10343 v h) b110 b7 b5
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b74 : ¬ v 74 := u7x6 (d16502 v h) b170 b275 b243 b171 b21 b242
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b27 : v 27 := u5x0 h.g15.c1738 b29 b74 (neg2 b79) (neg2 b80)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b30 : ¬ v 30 := u6x1 (d20922 v h) (neg2 b27) b153 (neg2 b26) (neg2 b2) b189
  have b116 : v 116 := u6x1 (d20799 v h) (neg2 b107) b17 b153 b189 (neg2 b2)
  have b11 : v 11 := u4x3 (d7686 v h) b30 (neg2 b79) (neg2 b80)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  exact u5x5 h.g12.c1346 b17 b21 b22 b67 b68

theorem d22052 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 72 ∨ ¬ v 10 ∨ v 7 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b8 : ¬ v 8 := u7x0 (d22048 v h) (neg2 b10) b7 b21 b189 (neg2 b2) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b80 : v 80 := u4x0 (d22022 v h) b3 b34 (neg2 b26)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b6 : v 6 := u8x0 (d22049 v h) (neg2 b38) b21 b189 (neg2 b2) (neg2 b80) b3 (neg2 b26)
  have b79 : v 79 := u9x0 (d22050 v h) (neg2 b38) b7 b21 b189 (neg2 b2) (neg2 b80) b153 (neg2 b26)
  have b5 : v 5 := u12x0 (d22051 v h) (neg2 b79) (neg2 b6) b275 (neg2 b10) b7 b21 b189 (neg2 b2) (neg2 b80) b153 (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b41 : v 41 := u13x3 (d22037 v h) (neg2 b5) (neg2 b79) b71 b168 (neg2 b6) b72 (neg2 b10) b189 (neg2 b2) (neg2 b80) b3 (neg2 b26)
  have b30 : v 30 := u5x2 h.g14.c1702 b27 b73 (neg2 b79) (neg2 b80)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  exact u5x5 h.g17.c2186 b42 b69 b46 b71 b72

theorem d22053 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 10 ∨ v 7 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b8 : ¬ v 8 := u7x0 (d22048 v h) (neg2 b10) b7 b21 b189 (neg2 b2) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  have b112 : v 112 := u4x3 (d17369 v h) b7 b110 b111
  have b68 : ¬ v 68 := u3x1 (d21888 v h) b7 b111
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b22 : v 22 := u5x2 h.g12.c1349 b17 b21 (neg2 b75) b68
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b30 : ¬ v 30 := u3x0 (d20409 v h) (neg2 b26) (neg2 b22)
  exact u6x6 (d12537 v h) (neg2 b80) b210 b174 b246 b30 b11

theorem d22054 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 7 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b80 : v 80 := u4x0 (d22022 v h) b3 b34 (neg2 b26)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b8 : ¬ v 8 := u7x0 (d22048 v h) (neg2 b10) b7 b21 b189 (neg2 b2) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b71 : ¬ v 71 := u9x0 (d22053 v h) (neg2 b10) b7 b21 b189 (neg2 b2) (neg2 b80) b3 (neg2 b26)
  have b72 : v 72 := u10x1 (d22052 v h) b71 (neg2 b10) b7 b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b112 : ¬ v 112 := u3x0 h.g22.c3186 (neg2 b72) b8
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b107 : ¬ v 107 := u6x0 (d20799 v h) b116 b17 b153 b189 (neg2 b2)
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b6 : v 6 := u5x0 h.g10.c1121 b73 (neg2 b70) b75 (neg2 b72)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b5 : v 5 := u12x0 (d22051 v h) (neg2 b79) (neg2 b6) b275 (neg2 b10) b7 b21 b189 (neg2 b2) (neg2 b80) b153 (neg2 b26)
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b20 : ¬ v 20 := u6x3 (d21300 v h) b189 (neg2 b74) b153 b17 (neg2 b2)
  have b68 : v 68 := u5x4 h.g12.c1337 b17 b21 (neg2 b74) b67
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b13 : v 13 := u4x1 (d7905 v h) b78 b7 (neg2 b68)
  have b77 : ¬ v 77 := u6x2 (d15006 v h) (neg2 b79) b20 (neg2 b80) b27 b19
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  exact u5x5 h.g11.c1217 b8 b77 b12 b14 (neg2 b72)

theorem d22055 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 79 ∨ ¬ v 6 ∨ v 10 ∨ v 7 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b16 : ¬ v 16 := u7x2 (d19613 v h) (neg2 b36) (neg2 b8) b189 b153 (neg2 b6) (neg2 b5)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b67 : v 67 := u5x3 h.g10.c1095 b3 b10 (neg2 b70) b16
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  exact u4x4 (d12032 v h) b7 (neg2 b67) b112 b110

theorem d22056 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 10 ∨ v 7 ∨ v 4 ∨ v 21 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b307 : v 307 := u6x4 (d16969 v h) b4 (neg2 b158) b308 b305 (neg2 b70)
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b204 : ¬ v 204 := u3x1 h.g48.c6814 (neg2 b307) b8
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d22057 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 72 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b80 : v 80 := u4x0 (d22022 v h) b3 b34 (neg2 b26)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b38 : ¬ v 38 := u8x1 (d22049 v h) b6 b21 b189 (neg2 b2) (neg2 b80) b3 (neg2 b26)
  exact u5x5 h.g15.c1861 b34 b69 b38 b71 b72

theorem d22058 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : v 80 := u4x0 (d22022 v h) b3 b34 (neg2 b26)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b7 : ¬ v 7 := u8x0 (d22047 v h) b4 b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b10 : ¬ v 10 := u8x0 (d22054 v h) b7 b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b8 : v 8 := u6x0 (d22056 v h) b10 b7 b4 b21 b3
  have b6 : v 6 := u8x0 (d22057 v h) b72 b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b79 : ¬ v 79 := u9x1 (d22055 v h) (neg2 b8) (neg2 b6) b10 b7 b189 (neg2 b2) b3 (neg2 b26)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b38 : ¬ v 38 := u9x1 (d22050 v h) b79 b7 b21 b189 (neg2 b2) (neg2 b80) b153 (neg2 b26)
  have b16 : ¬ v 16 := u7x2 (d19613 v h) (neg2 b36) (neg2 b8) b189 b153 (neg2 b6) (neg2 b5)
  have b71 : v 71 := u5x3 h.g15.c1861 b34 b69 b38 b72
  exact u5x5 h.g10.c1098 b3 b10 (neg2 b70) (neg2 b71) b16

theorem d22059 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 7 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b4 : v 4 := u7x0 (d22058 v h) b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b14 : ¬ v 14 := u6x0 (d19454 v h) b189 (neg2 b4) (neg2 b2) (neg2 b10) b153
  have b6 : ¬ v 6 := u6x0 (d19450 v h) b189 (neg2 b4) (neg2 b2) (neg2 b10) b153
  have b72 : ¬ v 72 := u5x4 h.g10.c1127 b6 b73 (neg2 b70) b14
  exact u9x9 (d22035 v h) b6 b72 (neg2 b7) b21 b189 (neg2 b2) b3 b34 (neg2 b26)

theorem d22060 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b4 : v 4 := u7x0 (d22058 v h) b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b80 : v 80 := u4x0 (d22022 v h) b3 b34 (neg2 b26)
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b8 : ¬ v 8 := u4x3 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4)
  have b10 : ¬ v 10 := u8x0 (d22059 v h) (neg2 b7) b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b6 : v 6 := u9x0 (d22035 v h) b72 (neg2 b7) b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b26)
  have b19 : ¬ v 19 := u3x2 (d20419 v h) (neg2 b4) (neg2 b6)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b79 : ¬ v 79 := u5x1 (d18143 v h) (neg2 b80) b5 b27 b19
  have b16 : v 16 := u5x4 h.g12.c1248 b8 b10 b78 b79
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  exact u3x3 (d20392 v h) (neg2 b24) (neg2 b16) (neg2 b4)

theorem d22061 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 189 ∨ ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b80 : v 80 := u4x0 (d22022 v h) b3 b34 (neg2 b26)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : v 4 := u7x0 (d22058 v h) b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b7 : ¬ v 7 := u7x0 (d22060 v h) b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b10 : ¬ v 10 := u8x0 (d22054 v h) b7 b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b6 : v 6 := u8x0 (d22057 v h) b72 b21 b189 (neg2 b2) b3 b34 (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b26)
  have b19 : ¬ v 19 := u3x2 (d20419 v h) (neg2 b4) (neg2 b6)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b79 : ¬ v 79 := u5x1 (d18143 v h) (neg2 b80) b5 b27 b19
  have b67 : ¬ v 67 := u4x0 (d10343 v h) b110 b7 b5
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b68 : v 68 := u5x4 h.g10.c1093 b3 b10 (neg2 b70) b67
  exact u3x3 (d21888 v h) b7 (neg2 b68) b111

theorem d22062 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 37 ∨ ¬ v 21 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u3x1 (d20417 v h) (neg2 b19) (neg2 b2)
  have b35 : ¬ v 35 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b37)
  exact u3x3 (d8738 v h) b35 b5 (neg2 b19)

theorem d22063 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 7 ∨ v 19 ∨ ¬ v 77 ∨ v 20 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b27 : ¬ v 27 := u10x3 (d21240 v h) b3 b163 (neg2 b7) b6 (neg2 b26) b20 (neg2 b158) b17 (neg2 b2)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  exact u6x6 (d17228 v h) (neg2 b77) b27 b196 (neg2 b199) b198 b197

theorem d22064 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 38 ∨ v 111 ∨ v 27 ∨ v 19 ∨ ¬ v 77 ∨ v 23 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 101 ∨ v 153 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b31 : v 31 := u5x1 (d15062 v h) b23 (neg2 b74) (neg2 b80) (neg2 b77)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b33 : ¬ v 33 := u4x2 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b39)
  have b30 : ¬ v 30 := u4x0 h.g6.c530 (neg2 b31) (neg2 b38) (neg2 b39)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b75 : v 75 := u5x3 h.g14.c1699 b27 b73 b30 (neg2 b80)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  exact u12x12 (d21446 v h) b107 b125 b161 b197 b162 b126 b198 b27 b19 b111 b81 b101

theorem d22065 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 27 ∨ v 237 ∨ v 201 ∨ v 168 ∨ v 35 ∨ v 28 ∨ ¬ v 77 ∨ v 20 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b204 : ¬ v 204 := u6x5 (d15065 v h) b28 b201 b202 (neg2 b80) (neg2 b77)
  exact u5x5 h.g38.c4826 b27 b35 b168 b204 b240

theorem d22066 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 6 ∨ ¬ v 7 ∨ v 19 ∨ ¬ v 77 ∨ ¬ v 37 ∨ v 23 ∨ v 20 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 101 ∨ v 153 ∨ v 261 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : ¬ v 8 := u6x1 (d22024 v h) (neg2 b6) (neg2 b10) (neg2 b7) b189 b153
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b79 : ¬ v 79 := u6x0 (d15006 v h) b20 (neg2 b77) (neg2 b80) b27 b19
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b75 : ¬ v 75 := u10x0 (d22065 v h) b27 b237 b201 b168 b35 b28 (neg2 b77) b20 (neg2 b80)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b30 : v 30 := u5x2 h.g14.c1699 b27 b73 b75 (neg2 b80)
  have b38 : ¬ v 38 := u13x1 (d22064 v h) b107 b111 b27 b19 (neg2 b77) b23 b189 (neg2 b2) (neg2 b80) b101 b153 (neg2 b26)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  exact u4x4 (d19538 v h) b11 b38 b189 b153

theorem d22067 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 77 ∨ v 23 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 153 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b107 : ¬ v 107 := u6x0 (d20799 v h) b116 b17 b153 b189 (neg2 b2)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b31 : v 31 := u5x1 (d15062 v h) b23 (neg2 b74) (neg2 b80) (neg2 b77)
  have b13 : v 13 := u4x2 (d13174 v h) (neg2 b68) b23 (neg2 b74)
  exact u4x4 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26) (neg2 b31)

theorem d22068 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 68 ∨ v 171 ∨ v 207 ∨ v 243 ∨ v 9 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b67 : ¬ v 67 := u7x0 (d21674 v h) (neg2 b70) b9 b171 b207 b243 b10
  exact u5x5 h.g10.c1093 b3 b10 (neg2 b70) b67 b68

theorem d22069 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 10 ∨ v 19 ∨ ¬ v 77 ∨ ¬ v 37 ∨ v 23 ∨ v 20 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b6 : v 6 := u9x0 (d22063 v h) (neg2 b7) b19 (neg2 b77) b20 (neg2 b2) (neg2 b80) b3 (neg2 b26)
  exact u15x15 (d22066 v h) (neg2 b10) (neg2 b6) (neg2 b7) b19 (neg2 b77) (neg2 b37) b23 b20 b189 (neg2 b2) (neg2 b80) b101 b153 b261 (neg2 b26)

theorem d22070 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 8 ∨ v 132 ∨ v 4 ∨ v 20 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b272 : v 272 := u4x2 (d17377 v h) b132 b271 b270
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  exact u2x2 h.g46.c6520 (neg2 b272) b240

theorem d22071 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b80 : v 80 := u4x0 (d22022 v h) b3 b34 (neg2 b26)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b21 : v 21 := u6x0 (d22061 v h) b189 (neg2 b2) b3 b34 (neg2 b26)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b20 : ¬ v 20 := u5x1 (d20685 v h) (neg2 b21) b153 b189 (neg2 b2)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b77 : v 77 := u5x1 h.g13.c1444 b20 b78 b23 b24
  have b19 : ¬ v 19 := u4x0 (d22062 v h) (neg2 b37) (neg2 b21) (neg2 b2)
  have b68 : ¬ v 68 := u8x0 (d22067 v h) (neg2 b77) b23 b189 (neg2 b2) (neg2 b80) b153 (neg2 b26)
  have b10 : v 10 := u7x0 (d22068 v h) b68 b171 b207 b243 b9 b3
  have b4 : ¬ v 4 := u3x2 (d20425 v h) (neg2 b10) (neg2 b21)
  have b7 : ¬ v 7 := u12x0 (d22069 v h) (neg2 b10) b19 (neg2 b77) (neg2 b37) b23 b20 b189 (neg2 b2) (neg2 b80) b3 (neg2 b26)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b8 : ¬ v 8 := u4x0 h.g3.c271 (neg2 b10) (neg2 b36) (neg2 b37)
  have b6 : v 6 := u6x0 (d22070 v h) b8 b132 b4 b20 b3
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b79 : ¬ v 79 := u6x0 (d15006 v h) b20 (neg2 b77) (neg2 b80) b27 b19
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b112 : v 112 := u4x3 (d17369 v h) b7 b110 b111
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b148 : ¬ v 148 := u5x2 (d17158 v h) (neg2 b77) b32 b147 b146
  have b220 : ¬ v 220 := u5x2 (d17271 v h) (neg2 b77) b32 b218 b219
  have b256 : ¬ v 256 := u5x2 (d17318 v h) (neg2 b77) b32 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d22072 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ ¬ v 266 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b338 : v 338 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr z))
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b180 : v 180 := u2x1 h.g51.c7067 (neg2 b338)
  have b19 : v 19 := u3x2 h.g51.c7070 (neg2 b338) (neg2 b163)
  have b23 : v 23 := u3x2 h.g45.c6477 (neg2 b266) (neg2 b180)
  have b14 : v 14 := u3x1 (d12719 v h) (neg2 b180) b261
  exact u4x4 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d22073 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 307 ∨ v 339 ∨ v 311 ∨ ¬ v 266 ∨ v 275 ∨ ¬ v 2 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b337 : ¬ v 337 := u1x0 (d21928 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b338 : ¬ v 338 := u3x0 (d22072 v h) (neg2 b266) b261
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b248 : ¬ v 248 := u8x1 (d22010 v h) b21 b338 b339 b311 (neg2 b266) b275 (neg2 b2)
  have b310 : v 310 := u9x1 (d21098 v h) b21 b338 (neg2 b244) b339 b311 b337 b309 b73
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b19 : v 19 := u3x2 h.g49.c6838 (neg2 b310) (neg2 b163)
  have b4 : v 4 := u6x0 (d16969 v h) (neg2 b158) b308 b305 b307 (neg2 b70)
  exact u3x3 (d20419 v h) (neg2 b4) (neg2 b6) (neg2 b19)

theorem d22075 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 5 ∨ ¬ v 189 ∨ ¬ v 2 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d22076 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 42 ∨ ¬ v 41 ∨ ¬ v 189 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b72 : v 72 := u6x1 (d22002 v h) b58 (neg2 b189) b42 (neg2 b41) b3
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b33 : v 33 := u4x1 (d19447 v h) (neg2 b72) (neg2 b189) b3
  exact u4x4 (d11564 v h) (neg2 b57) b73 (neg2 b33) (neg2 b25)

theorem d22077 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 21 ∨ ¬ v 189 ∨ ¬ v 2 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b303 : ¬ v 303 := u2x1 (d16344 v h) (neg2 b189)
  have b359 : ¬ v 359 := u2x1 (d16343 v h) (neg2 b189)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b61 : ¬ v 61 := u3x1 (d20406 v h) (neg2 b58) (neg2 b21)
  have b5 : ¬ v 5 := u5x1 (d22075 v h) (neg2 b58) (neg2 b189) (neg2 b2) (neg2 b26)
  have b358 : ¬ v 358 := u3x0 h.g53.c7236 (neg2 b163) b5
  have b330 : ¬ v 330 := u3x0 h.g51.c7004 (neg2 b163) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b302 : ¬ v 302 := u3x0 h.g48.c6772 (neg2 b163) b5
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b66 : ¬ v 66 := u5x2 (d16958 v h) (neg2 b244) b9 b302 b303
  have b68 : ¬ v 68 := u5x2 (d17059 v h) (neg2 b244) b9 b359 b358
  have b67 : ¬ v 67 := u5x2 (d17010 v h) (neg2 b244) b9 b330 b331
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d22078 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b189 : v 189 := u5x0 (d22071 v h) (neg2 b2) b3 b34 (neg2 b26)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b21 : v 21 := u8x0 (d22073 v h) b307 b339 b311 (neg2 b266) b275 (neg2 b2) b3
  have b58 : ¬ v 58 := u5x0 (d22077 v h) (neg2 b21) (neg2 b189) (neg2 b2) (neg2 b26)
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b33 : ¬ v 33 := u4x2 (d11564 v h) (neg2 b57) b73 (neg2 b25)
  have b230 : ¬ v 230 := u7x0 (d10106 v h) (neg2 b189) b33 b345 b317 b373 b34
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  exact u5x5 (d22076 v h) b58 b42 (neg2 b41) (neg2 b189) b3

theorem d22079 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ ¬ v 266 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b310 : v 310 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr z))
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b19 : v 19 := u3x2 h.g49.c6838 (neg2 b310) (neg2 b163)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b22 : v 22 := u3x2 h.g45.c6476 (neg2 b266) (neg2 b176)
  exact u4x4 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b19) (neg2 b22)

theorem d22080 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b337 : ¬ v 337 := u1x0 (d21928 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u4x0 (d22078 v h) b3 b34 (neg2 b26)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b189 : v 189 := u3x2 (d19729 v h) b2 b34
  have b50 : v 50 := u4x1 (d19499 v h) b34 b153 b2
  have b41 : v 41 := u4x1 (d21931 v h) b2 b3 b34
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b338 : ¬ v 338 := u3x0 (d22072 v h) (neg2 b266) b261
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b58 : v 58 := u5x0 (d22076 v h) b42 (neg2 b41) (neg2 b189) b3
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b310 : ¬ v 310 := u3x0 (d22079 v h) (neg2 b266) b261
  have b21 : v 21 := u9x0 (d21098 v h) b310 b338 (neg2 b244) b339 b311 b337 b309 b73
  have b53 : ¬ v 53 := u3x0 (d20397 v h) (neg2 b50) (neg2 b21)
  have b51 : v 51 := u8x3 (d9774 v h) b53 (neg2 b244) b89 (neg2 b163) b379 b351 b323
  have b59 : ¬ v 59 := u4x3 h.g9.c764 (neg2 b50) (neg2 b51) (neg2 b58)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d22083 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 74 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr z))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b67 : v 67 := u5x3 h.g12.c1338 b17 b21 (neg2 b74) (neg2 b76)
  exact u2x2 (d16346 v h) (neg2 b115) (neg2 b67)

theorem d22084 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 6 ∨ v 21 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b76 : ¬ v 76 := u3x0 (d22083 v h) (neg2 b74) b21
  have b27 : v 27 := u7x2 (d18397 v h) b75 (neg2 b25) b6 b73 b76 (neg2 b3)
  exact u8x8 (d17778 v h) (neg2 b27) b75 (neg2 b25) b6 b76 (neg2 b69) b17 (neg2 b3)

theorem d22085 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 21 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b75 : v 75 := u4x0 (d22084 v h) b6 b21 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b74 : ¬ v 74 := u4x3 (d16373 v h) b21 (neg2 b75) b17
  have b76 : v 76 := u6x2 (d18037 v h) (neg2 b25) b74 b6 b17 (neg2 b3)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b66 : v 66 := u5x2 h.g12.c1332 b17 b21 (neg2 b75) (neg2 b76)
  exact u3x3 (d16321 v h) (neg2 b66) b116 b115

theorem d22086 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 20 ∨ v 21 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b6 : v 6 := u3x0 (d22085 v h) b21 (neg2 b3)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : v 79 := u5x3 h.g13.c1490 b20 b21 b78 b80
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b76 : ¬ v 76 := u3x0 (d22083 v h) (neg2 b74) b21
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b57 : ¬ v 57 := u7x2 (d17876 v h) (neg2 b25) b75 b76 (neg2 b6) b73 (neg2 b3)
  exact u8x8 (d16757 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)

theorem d22087 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 80 ∨ v 21 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b6 : v 6 := u3x0 (d22085 v h) b21 (neg2 b3)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1699 b27 b73 b75 (neg2 b80)
  have b74 : v 74 := u5x2 h.g14.c1681 b27 b73 b75 (neg2 b80)
  have b76 : ¬ v 76 := u3x0 (d22083 v h) (neg2 b74) b21
  have b57 : ¬ v 57 := u7x2 (d17876 v h) (neg2 b25) b75 b76 (neg2 b6) b73 (neg2 b3)
  exact u8x8 (d16757 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)

theorem d22088 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 21 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b6 : v 6 := u3x0 (d22085 v h) b21 (neg2 b3)
  have b80 : v 80 := u4x0 (d22086 v h) b20 b21 (neg2 b3)
  have b75 : v 75 := u4x0 (d22087 v h) (neg2 b80) b21 (neg2 b3)
  have b74 : ¬ v 74 := u4x3 (d16373 v h) b21 (neg2 b75) b17
  have b76 : ¬ v 76 := u5x4 h.g13.c1494 b20 b21 b78 (neg2 b75)
  exact u6x6 (d17857 v h) (neg2 b25) b74 (neg2 b6) b76 b17 (neg2 b3)

theorem d22089 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 153 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b33 : v 33 := u8x2 (d17575 v h) b76 (neg2 b25) (neg2 b6) (neg2 b153) (neg2 b79) b17 (neg2 b3)
  exact u4x4 (d11400 v h) b76 b73 (neg2 b33) (neg2 b25)

theorem d22090 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 21 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b20 : v 20 := u3x0 (d22088 v h) b21 (neg2 b3)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b6 : v 6 := u3x0 (d22085 v h) b21 (neg2 b3)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b153 : v 153 := u6x5 (d22005 v h) b21 b189 b7 (neg2 b2) b80
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b76 : ¬ v 76 := u3x0 (d22083 v h) (neg2 b74) b21
  exact u5x5 (d22089 v h) b76 (neg2 b153) (neg2 b6) (neg2 b3) (neg2 b79)

theorem d22091 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b6 : v 6 := u3x0 (d22085 v h) b21 (neg2 b3)
  have b20 : v 20 := u3x0 (d22088 v h) b21 (neg2 b3)
  have b80 : v 80 := u5x0 (d22090 v h) b21 (neg2 b2) b189 (neg2 b3)
  have b75 : v 75 := u4x0 (d22087 v h) (neg2 b80) b21 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b76 : v 76 := u7x0 (d21296 v h) (neg2 b3) (neg2 b75) (neg2 b6) (neg2 b20) b17 (neg2 b2)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b66 : v 66 := u5x2 h.g12.c1332 b17 b21 (neg2 b75) (neg2 b76)
  exact u3x3 (d16321 v h) (neg2 b66) b116 b115

theorem d22092 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 74 ∨ ¬ v 77 ∨ v 23 ∨ ¬ v 2 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b142 : ¬ v 142 := u3x0 h.g25.c3386 (neg2 b74) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b13 : v 13 := u6x5 (d15274 v h) (neg2 b76) b250 b214 b178 b23
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b180 : v 180 := u9x4 (d19637 v h) b31 b143 b215 b251 b250 b214 (neg2 b77) b142
  exact u5x5 (d17203 v h) (neg2 b77) b31 (neg2 b180) b178 b179

theorem d22093 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 77 ∨ v 23 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b76 : ¬ v 76 := u6x0 (d22092 v h) (neg2 b74) (neg2 b77) b23 (neg2 b2) (neg2 b26)
  have b27 : v 27 := u7x2 (d18397 v h) b75 (neg2 b25) b6 b73 b76 (neg2 b3)
  exact u8x8 (d17778 v h) (neg2 b27) b75 (neg2 b25) b6 b76 (neg2 b69) b17 (neg2 b3)

theorem d22094 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 75 ∨ v 153 ∨ ¬ v 2 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b74 : ¬ v 74 := u4x3 (d16437 v h) (neg2 b76) (neg2 b75) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u6x0 (d20799 v h) b116 b17 b153 b189 (neg2 b2)
  exact u3x3 (d17353 v h) b73 b106 b107

theorem d22095 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 20 ∨ v 6 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b21 : v 21 := u4x0 (d22091 v h) (neg2 b2) b189 (neg2 b3)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b77 : v 77 := u5x1 h.g13.c1444 b20 b78 b23 b24
  have b75 : v 75 := u7x0 (d22093 v h) (neg2 b77) b23 b6 (neg2 b2) (neg2 b3) (neg2 b26)
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b76 : ¬ v 76 := u5x0 (d22094 v h) (neg2 b75) b153 (neg2 b2) b189
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b74 : v 74 := u6x1 (d18037 v h) (neg2 b25) b76 b6 b17 (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b15 : v 15 := u4x3 (d10805 v h) b24 (neg2 b74) (neg2 b75)
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b146 : ¬ v 146 := u3x0 h.g25.c3411 (neg2 b74) b24
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b184 : ¬ v 184 := u5x2 (d17214 v h) (neg2 b77) b32 b182 b183
  have b220 : ¬ v 220 := u5x2 (d17271 v h) (neg2 b77) b32 b218 b219
  have b256 : ¬ v 256 := u5x2 (d17318 v h) (neg2 b77) b32 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d22096 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 76 ∨ ¬ v 153 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b115 : v 115 := u4x1 (d17107 v h) b116 (neg2 b74) b17
  have b151 : v 151 := u5x4 (d17163 v h) (neg2 b74) b17 (neg2 b153) b152
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b87 : v 87 := u2x1 h.g25.c3441 (neg2 b151)
  have b33 : v 33 := u3x2 h.g25.c3446 (neg2 b151) (neg2 b83)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b35 : ¬ v 35 := u9x3 (d18082 v h) (neg2 b25) b75 (neg2 b69) (neg2 b41) (neg2 b33) b6 b73 (neg2 b3)
  have b19 : v 19 := u7x1 (d21283 v h) b35 (neg2 b76) b6 (neg2 b74) (neg2 b69) b17
  have b5 : v 5 := u7x1 (d21286 v h) b35 (neg2 b76) b6 (neg2 b74) (neg2 b69) b17
  exact u3x3 (d20417 v h) (neg2 b19) (neg2 b5) (neg2 b2)

theorem d22097 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 153 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b75 : v 75 := u6x0 (d22096 v h) (neg2 b76) (neg2 b153) b6 (neg2 b2) (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b74 : ¬ v 74 := u4x3 (d16437 v h) (neg2 b76) (neg2 b75) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : v 101 := u3x1 (d12727 v h) b34 (neg2 b82)
  exact u3x3 (d20572 v h) (neg2 b101) b106 b6

theorem d22098 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 76 ∨ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b27 : v 27 := u7x2 (d18397 v h) b75 (neg2 b25) b6 b73 b76 (neg2 b3)
  have b70 : ¬ v 70 := u5x2 h.g10.c1120 b6 b73 b75 b76
  have b69 : ¬ v 69 := u8x5 (d17778 v h) (neg2 b27) b75 (neg2 b25) b6 b76 b17 (neg2 b3)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  exact u2x2 h.g22.c3094 (neg2 b101) b69

theorem d22099 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ v 6 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b76 : ¬ v 76 := u6x0 (d22097 v h) (neg2 b153) b6 (neg2 b2) (neg2 b3) b34
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b74 : v 74 := u6x1 (d18037 v h) (neg2 b25) b76 b6 b17 (neg2 b3)
  have b75 : ¬ v 75 := u5x0 (d17574 v h) (neg2 b74) b33 (neg2 b153) b17
  exact u4x4 (d22098 v h) b75 b76 b6 (neg2 b3)

theorem d22100 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 189 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u3x0 (d22080 v h) b34 (neg2 b26)
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b21 : v 21 := u4x0 (d22091 v h) (neg2 b2) b189 (neg2 b3)
  have b153 : ¬ v 153 := u5x0 (d22099 v h) b6 b34 (neg2 b2) (neg2 b3)
  have b20 : ¬ v 20 := u5x1 (d20685 v h) (neg2 b21) b153 b189 (neg2 b2)
  exact u7x7 (d22095 v h) b153 b20 b6 (neg2 b2) b189 (neg2 b3) (neg2 b26)

theorem d22101 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 77 ∨ v 23 ∨ v 153 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b74 : ¬ v 74 := u6x1 (d22092 v h) (neg2 b76) (neg2 b77) b23 (neg2 b2) (neg2 b26)
  have b107 : ¬ v 107 := u6x0 (d20799 v h) b116 b17 b153 b189 (neg2 b2)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  exact u3x3 (d17353 v h) b73 b106 b107

theorem d22102 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 76 ∨ ¬ v 6 ∨ v 29 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b30 : v 30 := u5x2 h.g15.c1752 b27 b29 b75 b76
  have b57 : ¬ v 57 := u7x2 (d17876 v h) (neg2 b25) b75 b76 (neg2 b6) b73 (neg2 b3)
  exact u8x8 (d16757 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)

theorem d22103 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 20 ∨ ¬ v 6 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b21 : v 21 := u4x0 (d22091 v h) (neg2 b2) b189 (neg2 b3)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b77 : v 77 := u5x1 h.g13.c1444 b20 b78 b23 b24
  have b76 : ¬ v 76 := u7x0 (d22101 v h) (neg2 b77) b23 b153 (neg2 b2) b189 (neg2 b26)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b146 : ¬ v 146 := u3x0 h.g25.c3411 (neg2 b74) b24
  have b75 : v 75 := u5x0 (d22102 v h) b76 (neg2 b6) b29 (neg2 b3)
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b15 : v 15 := u4x3 (d10805 v h) b24 (neg2 b74) (neg2 b75)
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b184 : ¬ v 184 := u5x2 (d17214 v h) (neg2 b77) b32 b182 b183
  have b220 : ¬ v 220 := u5x2 (d17271 v h) (neg2 b77) b32 b218 b219
  have b256 : ¬ v 256 := u5x2 (d17318 v h) (neg2 b77) b32 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d22104 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 76 ∨ ¬ v 153 ∨ v 20 ∨ ¬ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b151 : v 151 := u5x4 (d17163 v h) (neg2 b74) b17 (neg2 b153) b152
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b87 : v 87 := u2x1 h.g25.c3441 (neg2 b151)
  have b33 : v 33 := u3x2 h.g25.c3446 (neg2 b151) (neg2 b83)
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b240 : v 240 := u5x4 h.g38.c4844 b27 b35 b43 b204
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b238 : v 238 := u5x3 (d17280 v h) b93 (neg2 b240) b239 b237
  exact u2x2 h.g31.c4004 (neg2 b238) b95

theorem d22105 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 153 ∨ v 20 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b74 : ¬ v 74 := u6x0 (d22104 v h) (neg2 b76) (neg2 b153) b20 (neg2 b6) (neg2 b3)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  exact u3x3 (d17104 v h) b82 b116 b115

theorem d22106 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 189 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b6 : v 6 := u4x0 (d22100 v h) b189 b34 (neg2 b26)
  have b3 : v 3 := u3x0 (d22080 v h) b34 (neg2 b26)
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b21 : v 21 := u4x0 (d22091 v h) (neg2 b2) b189 (neg2 b3)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b153 : v 153 := u7x0 (d22103 v h) b20 (neg2 b6) (neg2 b2) b189 (neg2 b3) (neg2 b26)
  have b76 : ¬ v 76 := u6x0 (d22105 v h) (neg2 b153) b20 (neg2 b6) (neg2 b3) b34
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  have b75 : v 75 := u5x0 (d22102 v h) b76 (neg2 b6) b29 (neg2 b3)
  exact u5x5 (d17574 v h) (neg2 b75) (neg2 b74) b33 (neg2 b153) b17

theorem d22107 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 116 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr z))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  exact u3x3 (d17104 v h) b82 b116 b115

theorem d22108 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 153 ∨ v 7 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b107 : ¬ v 107 := u3x0 (d22107 v h) b116 b34
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b151 : v 151 := u5x4 (d17163 v h) (neg2 b74) b17 (neg2 b153) b152
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b87 : v 87 := u2x1 h.g25.c3441 (neg2 b151)
  have b33 : v 33 := u3x2 h.g25.c3446 (neg2 b151) (neg2 b83)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b44 : v 44 := u3x2 h.g22.c3181 (neg2 b111) (neg2 b87)
  exact u4x4 h.g7.c619 (neg2 b33) (neg2 b36) (neg2 b41) (neg2 b44)

theorem d22109 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b3 : v 3 := u3x0 (d22080 v h) b34 (neg2 b26)
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b21 : v 21 := u4x0 (d22091 v h) (neg2 b2) b189 (neg2 b3)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b6 : v 6 := u4x0 (d22100 v h) b189 b34 (neg2 b26)
  have b20 : v 20 := u4x0 (d22106 v h) b189 b34 (neg2 b26)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b153 : v 153 := u5x2 (d20685 v h) (neg2 b21) (neg2 b20) b189 (neg2 b2)
  have b76 : ¬ v 76 := u4x0 (d22108 v h) (neg2 b153) b7 b34
  have b75 : ¬ v 75 := u7x2 (d21296 v h) b76 (neg2 b3) (neg2 b6) (neg2 b20) b17 (neg2 b2)
  exact u5x5 (d22102 v h) b75 b76 (neg2 b6) b29 (neg2 b3)

theorem d22110 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 189 ∨ ¬ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b33 : v 33 := u4x0 (d17918 v h) (neg2 b189) (neg2 b76) b17
  have b107 : ¬ v 107 := u3x0 (d22107 v h) b116 b34
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b41 : v 41 := u4x0 (d8016 v h) b57 (neg2 b189) b17
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b35 : ¬ v 35 := u9x3 (d18082 v h) (neg2 b25) b75 (neg2 b69) (neg2 b41) (neg2 b33) b6 b73 (neg2 b3)
  have b5 : v 5 := u7x1 (d21286 v h) b35 (neg2 b76) b6 (neg2 b74) (neg2 b69) b17
  have b19 : v 19 := u7x1 (d21283 v h) b35 (neg2 b76) b6 (neg2 b74) (neg2 b69) b17
  exact u3x3 (d20417 v h) (neg2 b19) (neg2 b5) (neg2 b2)

theorem d22111 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 189 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b76 : ¬ v 76 := u6x0 (d22110 v h) b6 (neg2 b2) (neg2 b189) (neg2 b3) b34
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b74 : v 74 := u6x1 (d18037 v h) (neg2 b25) b76 b6 b17 (neg2 b3)
  have b75 : v 75 := u4x0 (d22098 v h) b76 b6 (neg2 b3)
  exact u5x5 (d17777 v h) (neg2 b75) b33 (neg2 b189) (neg2 b74) b17

theorem d22112 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b3 : v 3 := u3x0 (d22080 v h) b34 (neg2 b26)
  have b189 : v 189 := u3x0 (d22109 v h) b34 (neg2 b26)
  have b6 : v 6 := u5x0 (d22111 v h) (neg2 b2) b34 (neg2 b189) (neg2 b3)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b33 : v 33 := u4x0 (d17918 v h) (neg2 b189) (neg2 b76) b17
  have b107 : ¬ v 107 := u3x0 (d22107 v h) b116 b34
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b41 : v 41 := u4x0 (d8016 v h) b57 (neg2 b189) b17
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b21 : v 21 := u3x2 (d22083 v h) (neg2 b76) (neg2 b74)
  have b187 : v 187 := u5x3 (d17219 v h) (neg2 b74) b17 b188 (neg2 b189)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b58 : ¬ v 58 := u5x0 (d22077 v h) (neg2 b21) (neg2 b189) (neg2 b2) (neg2 b26)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b158 : ¬ v 158 := u6x5 (d9168 v h) b58 b356 b328 b384 b57
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b5 : v 5 := u8x0 (d11698 v h) b197 b161 (neg2 b74) b17 b35 b57 (neg2 b76)
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b323 : ¬ v 323 := u3x0 h.g50.c6945 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b240 : v 240 := u5x4 h.g38.c4841 b27 b35 (neg2 b163) b51
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b52 : v 52 := u10x8 (d8977 v h) (neg2 b240) b296 b352 b380 b324 b379 b351 b323 b295
  have b77 : ¬ v 77 := u6x0 (d17172 v h) b27 (neg2 b163) b161 b162 b160
  have b36 : ¬ v 36 := u4x1 h.g7.c647 (neg2 b33) (neg2 b49) (neg2 b52)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  exact u3x3 h.g22.c3180 (neg2 b111) (neg2 b83) b36

theorem d22113 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b189 : v 189 := u3x0 (d22109 v h) b34 (neg2 b26)
  have b3 : v 3 := u3x0 (d22080 v h) b34 (neg2 b26)
  have b6 : v 6 := u5x0 (d22111 v h) (neg2 b2) b34 (neg2 b189) (neg2 b3)
  have b76 : ¬ v 76 := u4x0 (d22112 v h) (neg2 b2) b34 (neg2 b26)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  have b75 : ¬ v 75 := u5x0 (d17777 v h) b33 (neg2 b189) (neg2 b74) b17
  have b41 : ¬ v 41 := u8x1 (d17872 v h) (neg2 b25) (neg2 b189) (neg2 b74) b76 (neg2 b6) b17 (neg2 b3)
  have b57 : ¬ v 57 := u7x2 (d17876 v h) (neg2 b25) b75 b76 (neg2 b6) b73 (neg2 b3)
  exact u4x4 (d8016 v h) b41 b57 (neg2 b189) b17

theorem d22114 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 366 ∨ ¬ v 9 ∨ ¬ v 21 ∨ v 310 ∨ v 274 ∨ v 367 ∨ v 311 ∨ v 275 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b365 : ¬ v 365 := u1x0 (d21929 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b256 : v 256 := u5x0 (d17069 v h) b367 b365 (neg2 b76) b366
  have b107 : ¬ v 107 := u3x0 (d22107 v h) b116 b34
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  exact u6x6 (d16973 v h) (neg2 b256) b24 b310 (neg2 b74) b311 b309

theorem d22115 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b337 : ¬ v 337 := u1x0 (d21928 v h) 
  have b3 : v 3 := u3x0 (d22080 v h) b34 (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b189 : v 189 := u3x0 (d22109 v h) b34 (neg2 b26)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b367 : ¬ v 367 := u3x0 h.g54.c7308 (neg2 b189) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b2 : ¬ v 2 := u3x0 (d22113 v h) b34 (neg2 b26)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b194 : ¬ v 194 := u4x1 (d16812 v h) b2 b34 b153
  have b50 : v 50 := u4x1 (d19499 v h) b34 b153 b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b6 : v 6 := u5x0 h.g36.c4700 b122 (neg2 b163) b194 b230
  have b338 : ¬ v 338 := u3x0 (d22072 v h) (neg2 b266) b261
  have b310 : ¬ v 310 := u3x0 (d22079 v h) (neg2 b266) b261
  have b21 : v 21 := u9x0 (d21098 v h) b310 b338 (neg2 b244) b339 b311 b337 b309 b73
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b9 : v 9 := u5x0 (d22020 v h) b49 (neg2 b50) b2 b34
  have b41 : v 41 := u6x2 (d21758 v h) b34 b49 b2 (neg2 b21) b4
  have b53 : ¬ v 53 := u3x0 (d20397 v h) (neg2 b50) (neg2 b21)
  have b51 : v 51 := u8x3 (d9774 v h) b53 (neg2 b244) b89 (neg2 b163) b379 b351 b323
  have b19 : ¬ v 19 := u3x1 (d20395 v h) (neg2 b51) (neg2 b50)
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b76 : ¬ v 76 := u10x0 (d22114 v h) b366 (neg2 b9) (neg2 b21) b310 b274 b367 b311 b275 b34
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  exact u8x8 (d17872 v h) (neg2 b25) (neg2 b41) (neg2 b189) (neg2 b74) b76 (neg2 b6) b17 (neg2 b3)

theorem d22116 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b21 : ¬ v 21 := u5x4 (d20428 v h) (neg2 b34) (neg2 b2) b153 b189
  have b20 : ¬ v 20 := u5x0 (d20912 v h) (neg2 b34) b153 (neg2 b2) b189
  exact u6x6 (d21382 v h) (neg2 b34) (neg2 b2) b21 b189 b153 b20

theorem d22117 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 311 ∨ v 339 ∨ v 24 ∨ v 338 ∨ v 310 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b337 : ¬ v 337 := u1x0 (d21928 v h) 
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b75 : ¬ v 75 := u6x5 (d17023 v h) (neg2 b256) b24 b337 b338 b339
  have b74 : ¬ v 74 := u6x3 (d16973 v h) (neg2 b256) b24 b310 b311 b309
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  exact u3x3 (d17353 v h) b73 b106 b107

theorem d22118 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 76 ∨ ¬ v 153 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b74 : v 74 := u6x1 (d18037 v h) (neg2 b25) b76 b6 b17 (neg2 b3)
  have b75 : v 75 := u4x0 (d22098 v h) b76 b6 (neg2 b3)
  exact u5x5 (d17574 v h) (neg2 b75) (neg2 b74) b33 (neg2 b153) b17

theorem d22119 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 2 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b365 : ¬ v 365 := u1x0 (d21929 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b19 : ¬ v 19 := u3x0 (d21832 v h) (neg2 b34) (neg2 b2)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b153 : v 153 := u4x0 (d22116 v h) b189 (neg2 b2) (neg2 b34)
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7300 (neg2 b153) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b21 : v 21 := u4x0 (d22091 v h) (neg2 b2) b189 (neg2 b3)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b24 : ¬ v 24 := u5x0 (d21686 v h) (neg2 b34) (neg2 b2) (neg2 b21) b189
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b256 : ¬ v 256 := u6x0 (d22117 v h) b311 b339 b24 b338 b310
  have b76 : ¬ v 76 := u5x3 (d17069 v h) b256 b367 b365 b366
  have b6 : v 6 := u4x0 (d22118 v h) b76 (neg2 b153) b33
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  have b75 : v 75 := u5x0 (d22102 v h) b76 (neg2 b6) b29 (neg2 b3)
  exact u5x5 (d17574 v h) (neg2 b75) (neg2 b74) b33 (neg2 b153) b17

theorem d22120 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 2 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b189 : v 189 := u3x0 (d22119 v h) (neg2 b2) (neg2 b26)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b71 : ¬ v 71 := u4x0 (d21491 v h) b33 (neg2 b189) b3
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b21 : v 21 := u8x0 (d22073 v h) b307 b339 b311 (neg2 b266) b275 (neg2 b2) b3
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b58 : ¬ v 58 := u5x0 (d22077 v h) (neg2 b21) (neg2 b189) (neg2 b2) (neg2 b26)
  have b53 : v 53 := u4x0 (d19513 v h) b37 b153 b9
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b50 : ¬ v 50 := u3x1 (d20397 v h) (neg2 b53) (neg2 b21)
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b49 : ¬ v 49 := u7x2 (d21934 v h) b71 (neg2 b57) b72 b58 b50 b69
  have b41 : v 41 := u4x3 (d20876 v h) b49 b50 b3
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  exact u5x5 (d22076 v h) b58 b42 (neg2 b41) (neg2 b189) b3

theorem d22121 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 3 ∨ ¬ v 189 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b76 : ¬ v 76 := u4x2 (d17918 v h) b33 (neg2 b189) b17
  have b74 : v 74 := u6x1 (d18037 v h) (neg2 b25) b76 b6 b17 (neg2 b3)
  have b75 : v 75 := u4x0 (d22098 v h) b76 b6 (neg2 b3)
  exact u5x5 (d17777 v h) (neg2 b75) b33 (neg2 b189) (neg2 b74) b17

theorem d22122 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b189 : v 189 := u3x0 (d22119 v h) (neg2 b2) (neg2 b26)
  have b76 : ¬ v 76 := u4x2 (d17918 v h) b33 (neg2 b189) b17
  have b3 : v 3 := u3x0 (d22120 v h) (neg2 b2) (neg2 b26)
  have b6 : v 6 := u4x0 (d22121 v h) (neg2 b3) (neg2 b189) b33
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  have b75 : ¬ v 75 := u5x0 (d17777 v h) b33 (neg2 b189) (neg2 b74) b17
  have b41 : ¬ v 41 := u8x1 (d17872 v h) (neg2 b25) (neg2 b189) (neg2 b74) b76 (neg2 b6) b17 (neg2 b3)
  have b57 : ¬ v 57 := u7x2 (d17876 v h) (neg2 b25) b75 b76 (neg2 b6) b73 (neg2 b3)
  exact u4x4 (d8016 v h) b41 b57 (neg2 b189) b17

theorem d22123 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 3 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b75 : ¬ v 75 := u4x1 (d20548 v h) b17 b3 (neg2 b76)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b68 : v 68 := u6x2 (d20422 v h) (neg2 b34) b67 b17 b33 b66
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b156 : v 156 := u6x1 (d18890 v h) (neg2 b68) b71 b2 b3 (neg2 b70)
  have b4 : ¬ v 4 := u4x2 (d19693 v h) (neg2 b68) b71 b2
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b10 : v 10 := u7x1 (d20970 v h) b3 (neg2 b9) b42 (neg2 b68) b2 (neg2 b115)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b7 : ¬ v 7 := u7x0 (d22018 v h) (neg2 b9) (neg2 b11) (neg2 b10) b230 b194 b122
  have b13 : v 13 := u4x1 (d7905 v h) b78 b7 (neg2 b68)
  have b14 : v 14 := u7x1 (d14020 v h) b230 (neg2 b13) b194 b12 (neg2 b11) b122
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d22124 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 3 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b76 : ¬ v 76 := u4x0 (d22123 v h) b3 b189 (neg2 b26)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b67 : v 67 := u6x1 (d20422 v h) (neg2 b34) b68 b17 b33 b66
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b5 : v 5 := u3x2 h.g22.c3144 (neg2 b107) (neg2 b67)
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b157 : v 157 := u9x1 (d18074 v h) b2 b153 (neg2 b70) (neg2 b39) (neg2 b14) b156 b154 b189
  have b230 : ¬ v 230 := u5x2 (d18693 v h) b4 b307 b3 (neg2 b70)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b42 : v 42 := u7x3 (d15736 v h) b71 b2 (neg2 b5) (neg2 b43) b72 b69
  exact u4x4 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41) (neg2 b42)

theorem d22125 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 3 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b6 : v 6 := u4x0 (d22124 v h) b3 b189 (neg2 b26)
  have b76 : ¬ v 76 := u4x0 (d22123 v h) b3 b189 (neg2 b26)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b67 : v 67 := u6x1 (d20422 v h) (neg2 b34) b68 b17 b33 b66
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b5 : v 5 := u3x2 h.g22.c3144 (neg2 b107) (neg2 b67)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b71 : ¬ v 71 := u5x3 h.g10.c1096 b3 b10 (neg2 b70) b68
  have b14 : v 14 := u5x3 h.g10.c1108 b3 b10 b12 b68
  have b41 : ¬ v 41 := u13x4 (d19631 v h) b71 (neg2 b5) (neg2 b34) b2 b76 b72 (neg2 b84) b73 (neg2 b26) b69 (neg2 b25) b74
  have b157 : v 157 := u9x1 (d18074 v h) b2 b153 (neg2 b70) (neg2 b39) (neg2 b14) b156 b154 b189
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  exact u2x2 h.g25.c3482 (neg2 b157) b88

theorem d22126 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 4 ∨ v 41 ∨ v 21 ∨ ¬ v 74 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b67 : v 67 := u5x3 h.g12.c1337 b17 b21 (neg2 b74) b68
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  exact u6x6 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158) b154

theorem d22127 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 21 ∨ ¬ v 74 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b4 : ¬ v 4 := u8x1 (d19427 v h) (neg2 b34) b2 b41 (neg2 b26) b3 (neg2 b25) b101
  have b116 : ¬ v 116 := u6x0 (d22126 v h) b4 b41 b21 (neg2 b74) b2
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b68 : v 68 := u6x2 (d20422 v h) (neg2 b34) b67 b17 b33 b66
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  exact u6x6 (d18890 v h) (neg2 b68) b156 b71 b2 b3 (neg2 b70)

theorem d22128 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 229 ∨ v 193 ∨ v 8 ∨ ¬ v 7 ∨ ¬ v 11 ∨ v 192 ∨ v 228 ∨ v 72 ∨ v 68 ∨ v 42 ∨ ¬ v 6 ∨ v 3 ∨ v 189 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b12 : v 12 := u7x4 (d21867 v h) b230 (neg2 b7) (neg2 b11) b194 b8 b122
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b10 : ¬ v 10 := u5x3 (d19442 v h) (neg2 b6) (neg2 b12) b189 b3
  have b71 : v 71 := u7x3 (d21845 v h) b72 (neg2 b44) b42 (neg2 b7) b69 b2
  exact u5x5 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71) b68

theorem d22129 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 21 ∨ v 112 ∨ v 3 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : v 74 := u4x0 (d22125 v h) b3 b189 (neg2 b26)
  have b41 : v 41 := u5x0 (d22127 v h) b21 (neg2 b74) b3 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b6 : v 6 := u4x0 (d22124 v h) b3 b189 (neg2 b26)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b23 : v 23 := u5x3 h.g12.c1334 b17 b21 b66 b68
  have b67 : v 67 := u5x3 h.g12.c1337 b17 b21 (neg2 b74) b68
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b37 : v 37 := u5x1 h.g15.c1823 b33 b66 b39 (neg2 b84)
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b8 : ¬ v 8 := u7x2 (d21981 v h) (neg2 b6) b68 (neg2 b37) b189 (neg2 b7) b3
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b4 : v 4 := u15x0 (d22128 v h) b229 b193 b8 (neg2 b7) (neg2 b11) b192 b228 b72 b68 b42 (neg2 b6) b3 b189 b2
  have b14 : ¬ v 14 := u3x1 (d20420 v h) (neg2 b23) (neg2 b4)
  exact u8x8 (d21435 v h) b68 b14 (neg2 b4) b39 b33 (neg2 b34) b66 b3

theorem d22130 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 6 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b10 : ¬ v 10 := u6x2 (d22024 v h) (neg2 b6) (neg2 b8) (neg2 b7) b189 b153
  exact u6x6 (d22030 v h) (neg2 b8) b10 (neg2 b6) (neg2 b7) b189 b3

theorem d22131 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 194 ∨ v 230 ∨ ¬ v 11 ∨ v 71 ∨ v 42 ∨ ¬ v 6 ∨ v 3 ∨ v 189 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b8 : ¬ v 8 := u5x0 (d22130 v h) (neg2 b7) (neg2 b6) b3 b189
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b12 : v 12 := u7x4 (d21867 v h) b230 (neg2 b7) (neg2 b11) b194 b8 b122
  have b72 : v 72 := u7x0 (d21845 v h) (neg2 b44) b42 b71 (neg2 b7) b69 b2
  have b10 : ¬ v 10 := u5x3 (d19442 v h) (neg2 b6) (neg2 b12) b189 b3
  exact u3x3 (d16875 v h) (neg2 b72) b3 b10

theorem d22132 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 112 ∨ v 3 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b74 : v 74 := u4x0 (d22125 v h) b3 b189 (neg2 b26)
  have b6 : v 6 := u4x0 (d22124 v h) b3 b189 (neg2 b26)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b41 : v 41 := u5x0 (d22127 v h) b21 (neg2 b74) b3 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b116 : ¬ v 116 := u6x0 (d22129 v h) b21 b112 b3 b189 (neg2 b26)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b68 : v 68 := u6x2 (d20422 v h) (neg2 b34) b67 b17 b33 b66
  have b24 : v 24 := u5x4 h.g12.c1339 b17 b21 (neg2 b74) b67
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b156 : v 156 := u6x1 (d18890 v h) (neg2 b68) b71 b2 b3 (neg2 b70)
  have b4 : ¬ v 4 := u4x2 (d19693 v h) (neg2 b68) b71 b2
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b7 : ¬ v 7 := u10x0 (d22131 v h) b194 b230 (neg2 b11) b71 b42 (neg2 b6) b3 b189 b2
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b239 : ¬ v 239 := u3x0 h.g32.c4013 (neg2 b68) b7
  have b203 : ¬ v 203 := u3x0 h.g29.c3781 (neg2 b68) b7
  have b20 : ¬ v 20 := u3x1 (d20414 v h) (neg2 b36) (neg2 b34)
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b44 : v 44 := u3x2 h.g22.c3181 (neg2 b111) (neg2 b87)
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b45 : ¬ v 45 := u4x3 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44)
  have b204 : ¬ v 204 := u5x3 (d17233 v h) b7 b203 b201 b202
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  exact u5x5 h.g41.c5359 b29 b132 b45 b204 b240

theorem d22133 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 4 ∨ v 41 ∨ v 37 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  exact u6x6 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158) b154

theorem d22134 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 37 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b4 : ¬ v 4 := u8x1 (d19427 v h) (neg2 b34) b2 b41 (neg2 b26) b3 (neg2 b25) b101
  have b116 : ¬ v 116 := u5x0 (d22133 v h) b4 b41 b37 (neg2 b26)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  exact u6x6 (d18890 v h) (neg2 b68) b156 b71 b2 b3 (neg2 b70)

theorem d22135 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 112 ∨ v 3 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b21 : v 21 := u5x0 (d22132 v h) b112 b3 b189 (neg2 b26)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b41 : v 41 := u4x0 (d22134 v h) b37 b3 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b6 : v 6 := u4x0 (d22124 v h) b3 b189 (neg2 b26)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b8 : ¬ v 8 := u9x0 (d20940 v h) (neg2 b7) (neg2 b9) (neg2 b39) b68 b3 (neg2 b70) b189 (neg2 b6)
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b4 : v 4 := u15x0 (d22128 v h) b229 b193 b8 (neg2 b7) (neg2 b11) b192 b228 b72 b68 b42 (neg2 b6) b3 b189 b2
  have b10 : ¬ v 10 := u6x1 (d19692 v h) (neg2 b6) (neg2 b4) (neg2 b34) b189 b153
  have b14 : ¬ v 14 := u4x1 h.g3.c264 (neg2 b4) (neg2 b34) (neg2 b39)
  exact u5x5 h.g10.c1099 b3 b10 (neg2 b70) b14 b68

theorem d22136 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 3 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b6 : v 6 := u4x0 (d22124 v h) b3 b189 (neg2 b26)
  have b76 : ¬ v 76 := u4x0 (d22123 v h) b3 b189 (neg2 b26)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b21 : v 21 := u5x0 (d22132 v h) b112 b3 b189 (neg2 b26)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b41 : v 41 := u4x0 (d22134 v h) b37 b3 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b116 : ¬ v 116 := u5x0 (d22135 v h) b112 b3 b189 (neg2 b26)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b156 : v 156 := u6x1 (d18890 v h) (neg2 b68) b71 b2 b3 (neg2 b70)
  have b4 : ¬ v 4 := u4x2 (d19693 v h) (neg2 b68) b71 b2
  have b10 : v 10 := u7x1 (d20970 v h) b3 (neg2 b9) b42 (neg2 b68) b2 (neg2 b115)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b27 : ¬ v 27 := u4x1 h.g6.c512 (neg2 b26) (neg2 b34) (neg2 b35)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b30 : v 30 := u5x2 h.g15.c1752 b27 b29 b75 b76
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d22137 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b6 : v 6 := u4x0 (d22124 v h) b3 b189 (neg2 b26)
  have b74 : v 74 := u4x0 (d22125 v h) b3 b189 (neg2 b26)
  have b75 : v 75 := u4x0 (d22136 v h) b3 b189 (neg2 b26)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b112 : v 112 := u5x1 (d22135 v h) (neg2 b116) b3 b189 (neg2 b26)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b5 : v 5 := u3x2 h.g22.c3144 (neg2 b107) (neg2 b67)
  have b31 : ¬ v 31 := u4x1 h.g6.c516 (neg2 b26) (neg2 b34) (neg2 b39)
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  have b13 : v 13 := u7x0 (d11145 v h) b214 b178 b250 b251 b215 b179
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d22138 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 21 ∨ ¬ v 3 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b6 : v 6 := u3x0 (d22085 v h) b21 (neg2 b3)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b76 : v 76 := u6x3 (d17857 v h) (neg2 b25) b74 (neg2 b6) b17 (neg2 b3)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : ¬ v 75 := u5x3 h.g12.c1332 b17 b21 b66 (neg2 b76)
  exact u2x2 h.g22.c3143 (neg2 b107) b75

theorem d22139 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 3 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr z))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b6 : v 6 := u3x0 (d22085 v h) b21 (neg2 b3)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b74 : v 74 := u4x0 (d22138 v h) b21 (neg2 b3) b66
  have b76 : ¬ v 76 := u3x0 (d22083 v h) (neg2 b74) b21
  have b75 : ¬ v 75 := u4x1 (d16373 v h) b21 b17 (neg2 b74)
  have b57 : ¬ v 57 := u7x2 (d17876 v h) (neg2 b25) b75 b76 (neg2 b6) b73 (neg2 b3)
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  exact u8x8 (d16757 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)

theorem d22140 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ v 41 ∨ v 69 ∨ ¬ v 5 ∨ v 116 ∨ v 6 ∨ ¬ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b42 : ¬ v 42 := u9x0 (d21664 v h) b115 b116 b156 b33 (neg2 b34) b2 b41 (neg2 b21)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b43 : ¬ v 43 := u7x4 (d15736 v h) b71 b2 (neg2 b5) b42 b72 b69
  exact u9x9 (d18417 v h) (neg2 b199) b376 b348 b320 b42 b85 b43 b122 b6

theorem d22141 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 50 ∨ v 69 ∨ ¬ v 9 ∨ ¬ v 5 ∨ v 116 ∨ v 6 ∨ ¬ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b156 : v 156 := u8x0 (d22140 v h) b41 b69 (neg2 b5) b116 b6 (neg2 b3) (neg2 b26)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b68 : v 68 := u6x2 (d20422 v h) (neg2 b34) b67 b17 b33 b66
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b42 : ¬ v 42 := u7x0 (d21691 v h) (neg2 b40) b67 (neg2 b34) b66 b41 (neg2 b21)
  have b242 : ¬ v 242 := u3x0 h.g32.c4035 (neg2 b87) b45
  have b134 : ¬ v 134 := u3x0 h.g24.c3338 (neg2 b87) b45
  have b194 : ¬ v 194 := u5x1 (d16894 v h) b90 b190 b192 b193
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b72 : v 72 := u7x5 (d15736 v h) b71 b2 (neg2 b5) b42 (neg2 b43) b69
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b10 : v 10 := u6x0 (d14397 v h) (neg2 b72) b134 b206 b242 b2
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d22142 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 112 ∨ ¬ v 9 ∨ ¬ v 76 ∨ v 6 ∨ ¬ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b5 : v 5 := u7x0 (d20546 v h) (neg2 b34) b160 b124 b196 b106 (neg2 b76)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b69 : ¬ v 69 := u8x1 (d17479 v h) b19 b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b41 : v 41 := u9x0 (d22141 v h) b50 b69 (neg2 b9) (neg2 b5) b116 b6 (neg2 b3) (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b67 : v 67 := u6x1 (d20422 v h) (neg2 b34) b68 b17 b33 b66
  have b83 : ¬ v 83 := u5x3 h.g15.c1819 b33 b37 b66 b68
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b20 : ¬ v 20 := u4x2 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b21)
  have b77 : v 77 := u5x1 h.g13.c1443 b20 b78 b23 (neg2 b76)
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b30 : v 30 := u8x6 (d21295 v h) (neg2 b76) (neg2 b77) b174 b210 b246 b138 b22
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d22143 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 6 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : v 3 := u3x0 (d22137 v h) b189 (neg2 b26)
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b5 : v 5 := u7x0 (d20546 v h) (neg2 b34) b160 b124 b196 b106 (neg2 b76)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b112 : ¬ v 112 := u8x1 (d21069 v h) (neg2 b76) (neg2 b34) b66 b153 (neg2 b75) b17 b189
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b69 : ¬ v 69 := u8x1 (d17479 v h) b19 b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b41 : v 41 := u9x0 (d22141 v h) b50 b69 (neg2 b9) (neg2 b5) b116 b6 (neg2 b3) (neg2 b26)
  have b68 : v 68 := u7x0 (d22142 v h) b112 (neg2 b9) (neg2 b76) b6 (neg2 b3) (neg2 b26)
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b27 : ¬ v 27 := u4x1 h.g6.c534 (neg2 b25) (neg2 b41) (neg2 b43)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b77 : ¬ v 77 := u7x2 (d18019 v h) b19 b27 (neg2 b199) b196 (neg2 b75) (neg2 b76)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  exact u4x4 (d17368 v h) b77 b110 b111 b112

theorem d22144 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : v 3 := u3x0 (d22137 v h) b189 (neg2 b26)
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b76 : ¬ v 76 := u4x0 (d22143 v h) b6 b189 (neg2 b26)
  have b153 : ¬ v 153 := u4x2 (d22118 v h) b6 b76 b33
  have b74 : v 74 := u6x1 (d18037 v h) (neg2 b25) b76 b6 b17 (neg2 b3)
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b41 : v 41 := u5x2 (d22133 v h) (neg2 b116) b4 b37 (neg2 b26)
  have b83 : ¬ v 83 := u5x3 h.g15.c1820 b33 b37 b66 (neg2 b84)
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b5 : v 5 := u3x2 h.g22.c3144 (neg2 b107) (neg2 b67)
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b157 : v 157 := u9x1 (d18074 v h) b2 b153 (neg2 b70) (neg2 b39) (neg2 b14) b156 b154 b189
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b331 : ¬ v 331 := u2x0 h.g51.c7009 b216
  have b43 : v 43 := u12x9 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 (neg2 b70) b118
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b230 : ¬ v 230 := u4x1 (d17386 v h) b2 (neg2 b67) b331
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b10 : ¬ v 10 := u14x11 (d19458 v h) b37 (neg2 b43) b193 b229 b68 b72 (neg2 b5) b33 b189 b4 b2 b153 (neg2 b70)
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d22145 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 74 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : v 3 := u3x0 (d22137 v h) b189 (neg2 b26)
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b6 : v 6 := u3x0 (d22144 v h) b189 (neg2 b26)
  have b76 : v 76 := u6x3 (d17857 v h) (neg2 b25) b74 (neg2 b6) b17 (neg2 b3)
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b67 : v 67 := u6x1 (d20422 v h) (neg2 b34) b68 b17 b33 b66
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b5 : v 5 := u3x2 h.g22.c3144 (neg2 b107) (neg2 b67)
  have b31 : ¬ v 31 := u4x1 h.g6.c516 (neg2 b26) (neg2 b34) (neg2 b39)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b80 : ¬ v 80 := u5x4 h.g14.c1687 b27 b73 b74 b31
  exact u6x6 (d19982 v h) b80 (neg2 b5) b10 b79 (neg2 b6) b78

theorem d22146 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 30 ∨ ¬ v 11 ∨ ¬ v 68 ∨ ¬ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g1.c82 (neg2 b11) (neg2 b30) (neg2 b31)
  exact u4x4 (d13914 v h) b14 (neg2 b68) b13 b2

theorem d22147 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b3 : v 3 := u3x0 (d22137 v h) b189 (neg2 b26)
  have b6 : v 6 := u3x0 (d22144 v h) b189 (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b76 : v 76 := u6x3 (d17857 v h) (neg2 b25) b74 (neg2 b6) b17 (neg2 b3)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b112 : ¬ v 112 := u8x1 (d21069 v h) (neg2 b76) (neg2 b34) b66 b153 (neg2 b75) b17 b189
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b68 : v 68 := u4x0 (d22145 v h) b74 b189 (neg2 b26)
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b30 : v 30 := u8x6 (d21295 v h) (neg2 b76) (neg2 b77) b174 b210 b246 b138 b22
  have b38 : ¬ v 38 := u4x3 h.g6.c515 (neg2 b26) (neg2 b30) (neg2 b34)
  have b31 : ¬ v 31 := u6x0 (d22146 v h) (neg2 b30) (neg2 b11) (neg2 b68) (neg2 b3) b2
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b40 : v 40 := u5x4 h.g15.c1836 b33 b37 b38 b67
  have b32 : v 32 := u5x4 h.g15.c1742 b27 b29 b74 b31
  exact u4x4 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34) (neg2 b40)

theorem d22148 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b74 : v 74 := u3x0 (d22147 v h) b189 (neg2 b26)
  have b3 : v 3 := u3x0 (d22137 v h) b189 (neg2 b26)
  have b6 : v 6 := u3x0 (d22144 v h) b189 (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b76 : v 76 := u5x1 (d22102 v h) b75 (neg2 b6) b29 (neg2 b3)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b40 : v 40 := u5x4 h.g15.c1821 b33 b37 b66 (neg2 b83)
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b32 : ¬ v 32 := u4x1 h.g6.c517 (neg2 b26) (neg2 b34) (neg2 b40)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b30 : v 30 := u5x2 h.g14.c1700 b27 b73 b75 b32
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d22149 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b3 : v 3 := u3x0 (d22137 v h) b189 (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b6 : v 6 := u3x0 (d22144 v h) b189 (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b74 : v 74 := u3x0 (d22147 v h) b189 (neg2 b26)
  have b75 : v 75 := u3x0 (d22148 v h) b189 (neg2 b26)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b76 : ¬ v 76 := u4x0 (d16437 v h) (neg2 b75) b17 (neg2 b74)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b41 : v 41 := u5x2 (d22133 v h) (neg2 b116) b4 b37 (neg2 b26)
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b31 : ¬ v 31 := u4x1 h.g6.c516 (neg2 b26) (neg2 b34) (neg2 b39)
  have b157 : v 157 := u6x3 (d18009 v h) b2 b156 b101 (neg2 b41) (neg2 b3)
  have b30 : v 30 := u5x2 h.g15.c1758 b27 b29 b31 b76
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d22150 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b189 : v 189 := u2x0 (d22149 v h) (neg2 b26)
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g28.c3686 (neg2 b188) (neg2 b84) b33

theorem d22151 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b337 : ¬ v 337 := u1x0 (d21928 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b189 : v 189 := u2x0 (d22149 v h) (neg2 b26)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b310 : ¬ v 310 := u3x0 (d22079 v h) (neg2 b266) b261
  have b338 : ¬ v 338 := u3x0 (d22072 v h) (neg2 b266) b261
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b21 : v 21 := u9x0 (d21098 v h) b310 b338 (neg2 b244) b339 b311 b337 b309 b73
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b76 : ¬ v 76 := u4x2 (d17918 v h) b33 (neg2 b189) b17
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u4x0 (d21491 v h) b33 (neg2 b189) b3
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  have b41 : v 41 := u4x2 (d20497 v h) (neg2 b189) b2 b3
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b58 : v 58 := u5x0 (d22076 v h) b42 (neg2 b41) (neg2 b189) b3
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b61 : ¬ v 61 := u3x1 (d20406 v h) (neg2 b58) (neg2 b21)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b75 : ¬ v 75 := u3x0 (d22150 v h) b3 (neg2 b26)
  have b27 : v 27 := u5x0 h.g15.c1752 b29 b30 b75 b76
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b62 : v 62 := u5x2 h.g21.c2971 b59 b61 b75 b76
  exact u4x4 h.g8.c683 (neg2 b34) (neg2 b38) (neg2 b58) (neg2 b62)

theorem d22152 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b337 : ¬ v 337 := u1x0 (d21928 v h) 
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b2 : ¬ v 2 := u2x0 (d22122 v h) (neg2 b26)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b189 : v 189 := u2x0 (d22149 v h) (neg2 b26)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b76 : ¬ v 76 := u4x2 (d17918 v h) b33 (neg2 b189) b17
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b338 : ¬ v 338 := u3x0 (d22072 v h) (neg2 b266) b261
  have b310 : ¬ v 310 := u3x0 (d22079 v h) (neg2 b266) b261
  have b21 : v 21 := u9x0 (d21098 v h) b310 b338 (neg2 b244) b339 b311 b337 b309 b73
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b3 : v 3 := u2x0 (d22151 v h) (neg2 b26)
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  have b75 : v 75 := u5x0 (d22102 v h) b76 (neg2 b6) b29 (neg2 b3)
  exact u5x5 (d17777 v h) (neg2 b75) b33 (neg2 b189) (neg2 b74) b17

theorem d22153 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected z)
  have b34 : v 34 := u2x0 (d22115 v h) (neg2 b26)
  exact u2x2 (d22152 v h) (neg2 b34) (neg2 b26)

theorem d22154 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 38 ∨ v 68 ∨ ¬ v 75 ∨ v 20 ∨ ¬ v 2 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b24 : v 24 := u5x4 h.g13.c1495 b20 b21 b78 (neg2 b75)
  have b22 : v 22 := u5x2 h.g12.c1349 b17 b21 (neg2 b75) b68
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g5.c419 (neg2 b22) (neg2 b24) (neg2 b38)
  exact u4x4 (d19517 v h) b15 b40 b189 b153

theorem d22155 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 2 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u4x3 (d22116 v h) b153 b189 (neg2 b2)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b20 : ¬ v 20 := u5x2 (d21289 v h) b3 b6 b17 (neg2 b2)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b116 : v 116 := u6x1 (d20799 v h) (neg2 b107) b17 b153 b189 (neg2 b2)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b240 : v 240 := u5x4 h.g36.c4591 b26 b34 (neg2 b158) b204
  have b230 : ¬ v 230 := u5x4 h.g36.c4592 b26 b34 (neg2 b158) b204
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b21 : v 21 := u8x0 (d22154 v h) (neg2 b38) b68 (neg2 b75) b20 (neg2 b2) b153 b189
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b77 : v 77 := u5x1 h.g13.c1444 b20 b78 b23 b24
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b374 : ¬ v 374 := u2x0 h.g55.c7365 b220
  have b36 : v 36 := u5x1 (d17086 v h) (neg2 b240) (neg2 b84) b374 b373
  have b28 : ¬ v 28 := u4x0 h.g6.c524 (neg2 b30) (neg2 b36) (neg2 b38)
  have b287 : v 287 := u6x5 (d16933 v h) (neg2 b240) b28 (neg2 b77) b286 b285
  have b194 : ¬ v 194 := u3x1 h.g47.c6646 (neg2 b287) b26
  have b27 : v 27 := u3x2 h.g47.c6647 (neg2 b287) (neg2 b199)
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b35 : ¬ v 35 := u4x2 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b38)
  exact u5x5 h.g37.c4763 b6 b35 b43 b194 b230

theorem d22156 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 23 ∨ v 68 ∨ v 76 ∨ ¬ v 2 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b14 : v 14 := u9x0 (d19672 v h) b76 b68 b73 (neg2 b4) (neg2 b2) b189 b3 (neg2 b70)
  exact u3x3 (d20420 v h) (neg2 b23) (neg2 b14) (neg2 b4)

theorem d22157 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 21 ∨ v 107 ∨ ¬ v 2 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b76 : ¬ v 76 := u3x0 (d22083 v h) (neg2 b74) b21
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b20 : ¬ v 20 := u6x3 (d21300 v h) b189 (neg2 b74) b153 b17 (neg2 b2)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b6 : v 6 := u4x0 (d22155 v h) (neg2 b2) b3 b189
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b34 : ¬ v 34 := u4x3 (d22116 v h) b153 b189 (neg2 b2)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b67 : v 67 := u5x3 h.g12.c1337 b17 b21 (neg2 b74) b68
  have b23 : v 23 := u5x3 h.g12.c1343 b17 b21 (neg2 b74) b68
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b24 : ¬ v 24 := u5x0 (d21955 v h) (neg2 b23) b189 (neg2 b2) b153
  have b8 : ¬ v 8 := u5x0 (d22130 v h) (neg2 b7) (neg2 b6) b3 b189
  have b79 : v 79 := u5x3 h.g13.c1492 b20 b21 b78 b24
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b4 : ¬ v 4 := u7x0 (d22156 v h) (neg2 b23) b68 b76 (neg2 b2) b3 b189
  have b194 : ¬ v 194 := u6x0 (d21412 v h) b8 b4 b34 b3 b26
  have b230 : ¬ v 230 := u6x0 (d21426 v h) b8 b4 b34 b3 b26
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b80 : v 80 := u5x2 (d21755 v h) b77 (neg2 b2) b20 b26
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b42 : v 42 := u7x1 (d19667 v h) b71 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  exact u4x4 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42) (neg2 b44)

theorem d22158 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 36 ∨ v 46 ∨ v 77 ∨ ¬ v 13 ∨ v 71 ∨ ¬ v 2 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b6 : v 6 := u4x0 (d22155 v h) (neg2 b2) b3 b189
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b72 : v 72 := u5x4 h.g17.c2186 b42 b69 b46 b71
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b8 : v 8 := u5x0 h.g11.c1199 b77 b78 b14 (neg2 b72)
  exact u6x6 (d20927 v h) (neg2 b8) (neg2 b10) (neg2 b36) b153 b189 (neg2 b6)

theorem d22159 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ v 21 ∨ v 75 ∨ ¬ v 2 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b116 : ¬ v 116 := u6x0 (d22157 v h) b21 b107 (neg2 b2) b3 b189
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : ¬ v 20 := u6x3 (d21300 v h) b189 (neg2 b74) b153 b17 (neg2 b2)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b24 : v 24 := u5x4 h.g12.c1339 b17 b21 (neg2 b74) b67
  have b23 : ¬ v 23 := u5x1 (d21955 v h) (neg2 b24) b189 (neg2 b2) b153
  have b80 : v 80 := u5x4 h.g13.c1496 b20 b21 b78 b23
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b68 : v 68 := u5x4 h.g12.c1337 b17 b21 (neg2 b74) b67
  have b13 : v 13 := u4x2 (d13174 v h) (neg2 b68) b23 (neg2 b74)
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b76 : ¬ v 76 := u3x0 (d22083 v h) (neg2 b74) b21
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b43 : v 43 := u5x0 h.g18.c2294 (neg2 b85) b46 b75 b76
  have b27 : ¬ v 27 := u4x1 h.g6.c534 (neg2 b25) (neg2 b41) (neg2 b43)
  have b5 : ¬ v 5 := u10x0 (d22158 v h) (neg2 b43) (neg2 b36) b46 b77 (neg2 b13) b71 (neg2 b2) b3 b189
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b19 : v 19 := u5x4 (d18143 v h) (neg2 b80) (neg2 b79) b5 b27
  exact u4x4 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b35) (neg2 b40)

theorem d22160 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 75 ∨ ¬ v 2 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : ¬ v 20 := u6x3 (d21300 v h) b189 (neg2 b74) b153 b17 (neg2 b2)
  have b6 : v 6 := u4x0 (d22155 v h) (neg2 b2) b3 b189
  have b34 : ¬ v 34 := u4x3 (d22116 v h) b153 b189 (neg2 b2)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b116 : ¬ v 116 := u6x0 (d22157 v h) b21 b107 (neg2 b2) b3 b189
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b24 : v 24 := u5x4 h.g12.c1339 b17 b21 (neg2 b74) b67
  have b23 : ¬ v 23 := u5x1 (d21955 v h) (neg2 b24) b189 (neg2 b2) b153
  have b80 : v 80 := u5x4 h.g13.c1496 b20 b21 b78 b23
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b154 : ¬ v 154 := u6x0 (d22159 v h) b21 b75 (neg2 b2) b3 b189
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  exact u4x4 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42) (neg2 b43)

theorem d22161 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 76 ∨ v 75 ∨ ¬ v 2 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u4x3 (d22116 v h) b153 b189 (neg2 b2)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x0 (d22160 v h) b75 (neg2 b2) b3 b189
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b13 : v 13 := u6x5 (d15274 v h) (neg2 b76) b250 b214 b178 b23
  have b20 : ¬ v 20 := u6x3 (d21300 v h) b189 (neg2 b74) b153 b17 (neg2 b2)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b77 : v 77 := u5x1 h.g13.c1444 b20 b78 b23 b24
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b6 : v 6 := u4x0 (d22155 v h) (neg2 b2) b3 b189
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b4 : ¬ v 4 := u3x2 (d20425 v h) (neg2 b10) (neg2 b21)
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b72 : ¬ v 72 := u4x0 (d21478 v h) (neg2 b157) (neg2 b21) b3
  have b8 : ¬ v 8 := u9x0 (d20933 v h) (neg2 b5) (neg2 b70) b68 b3 b110 b112 b189 (neg2 b6)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b194 : ¬ v 194 := u6x0 (d21412 v h) b8 b4 b34 b3 b26
  have b230 : ¬ v 230 := u6x0 (d21426 v h) b8 b4 b34 b3 b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  exact u10x10 (d19668 v h) b122 b14 b230 b12 b72 b194 (neg2 b41) b26 b69 (neg2 b25)

theorem d22162 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 66 ∨ v 81 ∨ ¬ v 88 ∨ v 4 ∨ v 67 ∨ ¬ v 37 ∨ ¬ v 21 ∨ v 34 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b42 : ¬ v 42 := u3x2 (d20377 v h) (neg2 b21) (neg2 b45)
  exact u8x8 (d21933 v h) (neg2 b45) b81 (neg2 b37) b42 b4 b41 b3 b34

theorem d22163 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 171 ∨ v 207 ∨ v 243 ∨ ¬ v 76 ∨ v 154 ∨ ¬ v 37 ∨ ¬ v 21 ∨ v 75 ∨ v 34 ∨ ¬ v 2 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b19 : ¬ v 19 := u4x0 (d22062 v h) (neg2 b37) (neg2 b21) (neg2 b2)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b72 : ¬ v 72 := u4x0 (d21478 v h) (neg2 b157) (neg2 b21) b3
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b33 : ¬ v 33 := u7x6 (d16240 v h) b72 b69 b71 b34 b26 (neg2 b25)
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b29 : ¬ v 29 := u4x0 h.g6.c527 (neg2 b30) (neg2 b37) (neg2 b38)
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b66 : ¬ v 66 := u9x8 (d21379 v h) b9 b136 b171 b207 b243 b206 b242 b170
  have b41 : v 41 := u10x0 (d22162 v h) b66 b81 (neg2 b88) b4 b67 (neg2 b37) (neg2 b21) b34 b3
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b42 : v 42 := u7x1 (d19667 v h) b71 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b43 : v 43 := u5x0 h.g18.c2268 b73 b46 b75 (neg2 b88)
  have b27 : ¬ v 27 := u4x1 h.g6.c534 (neg2 b25) (neg2 b41) (neg2 b43)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  exact u5x5 (d17743 v h) b19 b5 b27 (neg2 b76) (neg2 b79)

theorem d22164 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 75 ∨ ¬ v 2 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b21 : v 21 := u5x0 (d22160 v h) b75 (neg2 b2) b3 b189
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : ¬ v 20 := u6x3 (d21300 v h) b189 (neg2 b74) b153 b17 (neg2 b2)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b77 : v 77 := u5x1 h.g13.c1444 b20 b78 b23 b24
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b6 : v 6 := u4x0 (d22155 v h) (neg2 b2) b3 b189
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b34 : ¬ v 34 := u4x3 (d22116 v h) b153 b189 (neg2 b2)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b13 : v 13 := u6x5 (d15274 v h) (neg2 b76) b250 b214 b178 b23
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b68 : v 68 := u6x0 (d22161 v h) (neg2 b76) b75 (neg2 b2) b3 b189
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b207 : ¬ v 207 := u3x0 h.g29.c3806 (neg2 b68) b9
  have b171 : ¬ v 171 := u3x0 h.g27.c3574 (neg2 b68) b9
  have b4 : v 4 := u12x0 (d22163 v h) b171 b207 b243 (neg2 b76) b154 (neg2 b37) (neg2 b21) b75 b34 (neg2 b2) b3
  have b10 : ¬ v 10 := u3x0 (d20425 v h) (neg2 b21) (neg2 b4)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b31 : ¬ v 31 := u4x3 h.g1.c82 (neg2 b11) (neg2 b13) (neg2 b30)
  exact u9x9 (d19637 v h) b31 b143 b215 b251 b180 b250 b214 (neg2 b77) b142

theorem d22165 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 41 ∨ v 4 ∨ v 75 ∨ ¬ v 2 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b21 : v 21 := u5x0 (d22160 v h) b75 (neg2 b2) b3 b189
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : ¬ v 20 := u6x3 (d21300 v h) b189 (neg2 b74) b153 b17 (neg2 b2)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b77 : v 77 := u5x1 h.g13.c1444 b20 b78 b23 b24
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b34 : ¬ v 34 := u4x3 (d22116 v h) b153 b189 (neg2 b2)
  have b71 : ¬ v 71 := u5x0 (d21960 v h) b4 b154 b3 b34
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b58 : v 58 := u6x0 (d21396 v h) (neg2 b30) b72 b41 b71 b3
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b6 : v 6 := u4x0 (d22155 v h) (neg2 b2) b3 b189
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u5x2 (d21625 v h) b79 (neg2 b2) (neg2 b21) b26
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b8 : ¬ v 8 := u5x0 (d22130 v h) (neg2 b7) (neg2 b6) b3 b189
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b42 : v 42 := u10x0 (d18993 v h) (neg2 b87) b41 b4 b190 b226 b193 b229 b3 (neg2 b70)
  have b194 : ¬ v 194 := u6x0 (d21412 v h) b8 b4 b34 b3 b26
  have b44 : v 44 := u5x2 h.g38.c4955 b8 b122 b194 b60
  exact u4x4 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42) (neg2 b44)

theorem d22166 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 4 ∨ v 68 ∨ v 75 ∨ ¬ v 2 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b76 : ¬ v 76 := u5x0 (d22164 v h) b75 (neg2 b2) b3 b189
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b21 : v 21 := u5x0 (d22160 v h) b75 (neg2 b2) b3 b189
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : ¬ v 20 := u6x3 (d21300 v h) b189 (neg2 b74) b153 b17 (neg2 b2)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b77 : v 77 := u5x1 h.g13.c1444 b20 b78 b23 b24
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b6 : v 6 := u4x0 (d22155 v h) (neg2 b2) b3 b189
  have b34 : ¬ v 34 := u4x3 (d22116 v h) b153 b189 (neg2 b2)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : ¬ v 156 := u7x0 (d22165 v h) b41 b4 b75 (neg2 b2) b3 b189
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b66 : v 66 := u10x1 (d22162 v h) b41 b81 (neg2 b88) b4 b67 (neg2 b37) (neg2 b21) b34 b3
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b8 : ¬ v 8 := u9x0 (d20933 v h) (neg2 b5) (neg2 b70) b68 b3 b110 b112 b189 (neg2 b6)
  have b194 : ¬ v 194 := u6x0 (d21412 v h) b8 b4 b34 b3 b26
  have b230 : ¬ v 230 := u6x0 (d21426 v h) b8 b4 b34 b3 b26
  exact u4x4 (d7984 v h) b230 b3 b41 b194

theorem d22167 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 41 ∨ v 4 ∨ v 75 ∨ ¬ v 2 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b21 : v 21 := u5x0 (d22160 v h) b75 (neg2 b2) b3 b189
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : ¬ v 20 := u6x3 (d21300 v h) b189 (neg2 b74) b153 b17 (neg2 b2)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b77 : v 77 := u5x1 h.g13.c1444 b20 b78 b23 b24
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b34 : ¬ v 34 := u4x3 (d22116 v h) b153 b189 (neg2 b2)
  have b71 : ¬ v 71 := u5x0 (d21960 v h) b4 b154 b3 b34
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b6 : v 6 := u4x0 (d22155 v h) (neg2 b2) b3 b189
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u5x2 (d21625 v h) b79 (neg2 b2) (neg2 b21) b26
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b8 : ¬ v 8 := u5x0 (d22130 v h) (neg2 b7) (neg2 b6) b3 b189
  have b72 : ¬ v 72 := u6x0 (d21463 v h) b157 b154 b34 (neg2 b21) b3
  have b194 : ¬ v 194 := u6x0 (d21412 v h) b8 b4 b34 b3 b26
  have b230 : ¬ v 230 := u6x0 (d21426 v h) b8 b4 b34 b3 b26
  have b42 : v 42 := u7x1 (d19667 v h) b71 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  exact u4x4 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42) (neg2 b44)

theorem d22168 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 68 ∨ v 75 ∨ ¬ v 2 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b76 : ¬ v 76 := u5x0 (d22164 v h) b75 (neg2 b2) b3 b189
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b21 : v 21 := u5x0 (d22160 v h) b75 (neg2 b2) b3 b189
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : ¬ v 20 := u6x3 (d21300 v h) b189 (neg2 b74) b153 b17 (neg2 b2)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b77 : v 77 := u5x1 h.g13.c1444 b20 b78 b23 b24
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b6 : v 6 := u4x0 (d22155 v h) (neg2 b2) b3 b189
  have b34 : ¬ v 34 := u4x3 (d22116 v h) b153 b189 (neg2 b2)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b71 : ¬ v 71 := u5x0 (d21960 v h) b4 b154 b3 b34
  have b41 : v 41 := u7x0 (d22166 v h) b4 b68 b75 (neg2 b2) b3 b189
  have b156 : ¬ v 156 := u7x0 (d22167 v h) (neg2 b41) b4 b75 (neg2 b2) b3 b189
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b72 : ¬ v 72 := u4x0 (d21478 v h) (neg2 b157) (neg2 b21) b3
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b42 : v 42 := u7x1 (d19667 v h) b71 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b29 : ¬ v 29 := u4x0 h.g6.c527 (neg2 b30) (neg2 b37) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  have b10 : v 10 := u11x9 (d21626 v h) (neg2 b157) b118 b45 b34 (neg2 b70) b206 b242 b120 b136 b4
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  exact u4x4 (d19535 v h) b5 b35 b189 b153

theorem d22169 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 75 ∨ ¬ v 2 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b76 : ¬ v 76 := u5x0 (d22164 v h) b75 (neg2 b2) b3 b189
  have b6 : v 6 := u4x0 (d22155 v h) (neg2 b2) b3 b189
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b4 : v 4 := u6x0 (d22168 v h) b68 b75 (neg2 b2) b3 b189
  have b14 : v 14 := u9x0 (d19672 v h) b76 b68 b73 (neg2 b4) (neg2 b2) b189 b3 (neg2 b70)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  exact u4x4 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35) (neg2 b39)

theorem d22170 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 68 ∨ v 76 ∨ v 154 ∨ ¬ v 37 ∨ ¬ v 21 ∨ v 75 ∨ v 34 ∨ ¬ v 2 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b171 : ¬ v 171 := u3x0 h.g27.c3574 (neg2 b68) b9
  have b207 : ¬ v 207 := u3x0 h.g29.c3806 (neg2 b68) b9
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b19 : ¬ v 19 := u4x0 (d22062 v h) (neg2 b37) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b72 : ¬ v 72 := u4x0 (d21478 v h) (neg2 b157) (neg2 b21) b3
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b29 : ¬ v 29 := u4x0 h.g6.c527 (neg2 b30) (neg2 b37) (neg2 b38)
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b66 : ¬ v 66 := u9x8 (d21379 v h) b9 b136 b171 b207 b243 b206 b242 b170
  have b41 : v 41 := u10x0 (d22162 v h) b66 b81 (neg2 b88) b4 b67 (neg2 b37) (neg2 b21) b34 b3
  have b42 : v 42 := u7x1 (d19667 v h) b71 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  have b27 : ¬ v 27 := u4x1 h.g6.c534 (neg2 b25) (neg2 b41) (neg2 b43)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  exact u5x5 (d18124 v h) (neg2 b68) b5 (neg2 b79) b27 b19

theorem d22171 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 2 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b6 : v 6 := u4x0 (d22155 v h) (neg2 b2) b3 b189
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u4x3 (d22116 v h) b153 b189 (neg2 b2)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : ¬ v 20 := u6x3 (d21300 v h) b189 (neg2 b74) b153 b17 (neg2 b2)
  have b21 : v 21 := u5x0 (d22160 v h) b75 (neg2 b2) b3 b189
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b77 : v 77 := u5x1 h.g13.c1444 b20 b78 b23 b24
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b76 : ¬ v 76 := u5x0 (d22164 v h) b75 (neg2 b2) b3 b189
  have b68 : v 68 := u5x0 (d22169 v h) b75 (neg2 b2) b3 b189
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b4 : v 4 := u10x0 (d22170 v h) (neg2 b68) b76 b154 (neg2 b37) (neg2 b21) b75 b34 (neg2 b2) b3
  have b10 : ¬ v 10 := u3x0 (d20425 v h) (neg2 b21) (neg2 b4)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  have b40 : ¬ v 40 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b35)
  exact u4x4 (d19517 v h) b15 b40 b189 b153

theorem d22172 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 68 ∨ ¬ v 75 ∨ ¬ v 2 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b22 : v 22 := u5x2 h.g12.c1349 b17 b21 (neg2 b75) b68
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b20 : v 20 := u8x4 (d22154 v h) b21 (neg2 b38) b68 (neg2 b75) (neg2 b2) b153 b189
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b36 : ¬ v 36 := u4x2 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b38)
  exact u4x4 (d19599 v h) b7 b36 b189 b153

theorem d22173 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 2 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b75 : v 75 := u4x0 (d22171 v h) (neg2 b2) b3 b189
  have b76 : ¬ v 76 := u4x3 (d20548 v h) b17 (neg2 b75) b3
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u4x3 (d22116 v h) b153 b189 (neg2 b2)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b21 : v 21 := u6x0 (d22172 v h) b68 (neg2 b75) (neg2 b2) b153 b189
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b369 : ¬ v 369 := u2x0 h.g54.c7324 b148
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b20 : ¬ v 20 := u5x1 (d20685 v h) (neg2 b21) b153 b189 (neg2 b2)
  have b77 : v 77 := u5x1 h.g13.c1444 b20 b78 b23 b24
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b6 : v 6 := u4x0 (d22155 v h) (neg2 b2) b3 b189
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b71 : ¬ v 71 := u5x0 (d21960 v h) b4 b154 b3 b34
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b29 : ¬ v 29 := u4x0 h.g6.c527 (neg2 b30) (neg2 b37) (neg2 b38)
  have b80 : v 80 := u5x2 (d21625 v h) b79 (neg2 b2) (neg2 b21) b26
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b194 : ¬ v 194 := u8x0 (d21461 v h) b369 (neg2 b80) b285 (neg2 b77) b29 (neg2 b158) b26
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b10 : v 10 := u7x0 (d22068 v h) b68 b171 b207 b243 b9 b3
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b107 : ¬ v 107 := u14x2 (d21460 v h) b4 (neg2 b5) b71 b229 b193 b157 b226 b190 b154 b34 (neg2 b2) b3 b26
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b8 : ¬ v 8 := u9x0 (d20933 v h) (neg2 b5) (neg2 b70) b68 b3 b110 b112 b189 (neg2 b6)
  have b230 : ¬ v 230 := u6x0 (d21426 v h) b8 b4 b34 b3 b26
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d22174 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr z))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b6 : v 6 := u4x0 (d22155 v h) (neg2 b2) b3 b189
  have b75 : v 75 := u4x0 (d22171 v h) (neg2 b2) b3 b189
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b76 : ¬ v 76 := u4x3 (d20548 v h) b17 (neg2 b75) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b4 : v 4 := u4x0 (d22173 v h) (neg2 b2) b3 b189
  have b14 : v 14 := u9x0 (d19672 v h) b76 b68 b73 (neg2 b4) (neg2 b2) b189 b3 (neg2 b70)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  exact u4x4 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35) (neg2 b39)

theorem d22175 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 43 ∨ v 31 ∨ v 80 ∨ ¬ v 88 ∨ v 215 ∨ v 251 ∨ v 8 ∨ ¬ v 13 ∨ ¬ v 6 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b77 : v 77 := u5x1 h.g11.c1198 b8 b78 b14 b80
  have b143 : ¬ v 143 := u3x0 h.g25.c3396 (neg2 b88) b47
  exact u9x9 (d19637 v h) b31 b143 b215 b251 b180 b250 b214 (neg2 b77) b142

theorem d22176 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 68 ∨ v 21 ∨ v 75 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b2 : ¬ v 2 := u3x0 (d22174 v h) b3 b189
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b67 : v 67 := u5x3 h.g12.c1337 b17 b21 (neg2 b74) b68
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b23 : v 23 := u5x3 h.g12.c1334 b17 b21 b66 b68
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b215 : ¬ v 215 := u3x0 h.g30.c3860 (neg2 b84) b39
  have b251 : ¬ v 251 := u3x0 h.g33.c4092 (neg2 b84) b39
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b13 : v 13 := u4x0 (d19536 v h) b39 b189 b153
  have b20 : ¬ v 20 := u4x2 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b23)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b8 : ¬ v 8 := u5x0 (d22130 v h) (neg2 b7) (neg2 b6) b3 b189
  have b76 : ¬ v 76 := u3x0 (d22083 v h) (neg2 b74) b21
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b41 : v 41 := u6x2 (d22126 v h) (neg2 b116) b4 b21 (neg2 b74) b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b79 : v 79 := u5x3 h.g13.c1490 b20 b21 b78 b80
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b31 : ¬ v 31 := u4x3 h.g1.c82 (neg2 b11) (neg2 b13) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  have b5 : ¬ v 5 := u11x0 (d22175 v h) (neg2 b43) b31 b80 (neg2 b88) b215 b251 b8 (neg2 b13) (neg2 b6) b3
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b71 : v 71 := u5x3 h.g17.c2186 b42 b69 b46 b72
  exact u5x5 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71) b68

theorem d22177 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 21 ∨ v 75 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b76 : ¬ v 76 := u3x0 (d22083 v h) (neg2 b74) b21
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b2 : ¬ v 2 := u3x0 (d22174 v h) b3 b189
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b23 : v 23 := u5x3 h.g12.c1334 b17 b21 b66 b68
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b4 : v 4 := u6x0 (d22176 v h) b68 b21 b75 b3 b189
  have b14 : ¬ v 14 := u3x1 (d20420 v h) (neg2 b23) (neg2 b4)
  exact u8x8 (d21435 v h) b68 b14 (neg2 b4) b39 b33 (neg2 b34) b66 b3

theorem d22178 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 75 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : ¬ v 2 := u3x0 (d22174 v h) b3 b189
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b76 : ¬ v 76 := u3x0 (d22083 v h) (neg2 b74) b21
  have b68 : v 68 := u5x0 (d22177 v h) b21 b75 b3 b189
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b24 : v 24 := u5x4 h.g12.c1339 b17 b21 (neg2 b74) b67
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b156 : v 156 := u6x1 (d18890 v h) (neg2 b68) b71 b2 b3 (neg2 b70)
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b15 : v 15 := u4x0 (d19517 v h) b40 b189 b153
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u3x0 (d21888 v h) (neg2 b68) b111
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b8 : ¬ v 8 := u5x0 (d22130 v h) (neg2 b7) (neg2 b6) b3 b189
  have b20 : ¬ v 20 := u4x2 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b24)
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b80 : v 80 := u5x4 h.g13.c1490 b20 b21 b78 b79
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b28 : ¬ v 28 := u4x2 h.g0.c76 (neg2 b7) (neg2 b11) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  have b44 : v 44 := u12x1 (d20099 v h) (neg2 b87) (neg2 b158) b203 b239 b131 b237 b129 b201 b28 (neg2 b77) b26
  have b48 : ¬ v 48 := u4x3 h.g1.c134 (neg2 b7) (neg2 b15) (neg2 b44)
  have b5 : ¬ v 5 := u4x0 h.g1.c126 (neg2 b7) (neg2 b43) (neg2 b44)
  have b42 : v 42 := u7x2 (d21483 v h) b71 b48 (neg2 b41) (neg2 b80) b69 b26
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  exact u4x4 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42) (neg2 b43)

theorem d22179 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 68 ∨ v 75 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u3x0 (d22174 v h) b3 b189
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b21 : v 21 := u4x0 (d22178 v h) b75 b3 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b33 : v 33 := u5x0 h.g15.c1819 b37 b66 (neg2 b83) b68
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b58 : ¬ v 58 := u3x0 (d20406 v h) (neg2 b61) (neg2 b21)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b41 : v 41 := u4x2 (d16876 v h) b58 b57 b3
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b62 : v 62 := u5x2 h.g20.c2837 b58 b69 b71 (neg2 b96)
  have b11 : ¬ v 11 := u4x1 h.g2.c191 (neg2 b9) (neg2 b61) (neg2 b62)
  have b46 : v 46 := u5x0 (d16472 v h) b11 b12 b194 b2
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  exact u4x4 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41) (neg2 b46)

theorem d22180 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 77 ∨ v 80 ∨ v 8 ∨ ¬ v 11 ∨ ¬ v 39 ∨ v 72 ∨ ¬ v 84 ∨ ¬ v 9 ∨ ¬ v 21 ∨ v 196 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 2 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b71 : ¬ v 71 := u5x3 h.g12.c1267 b8 b10 b12 b80
  have b14 : v 14 := u5x3 h.g12.c1270 b8 b10 b12 b80
  have b79 : v 79 := u5x3 h.g12.c1264 b8 b10 b12 b80
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b27 : ¬ v 27 := u7x4 (d12376 v h) b71 b2 b72 b26 (neg2 b5) b69
  have b35 : ¬ v 35 := u4x2 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b39)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  exact u9x9 (d21259 v h) b35 b161 b197 (neg2 b77) (neg2 b84) b196 b160 b27 b17

theorem d22181 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 35 ∨ ¬ v 41 ∨ v 72 ∨ v 76 ∨ v 75 ∨ ¬ v 34 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b42 : v 42 := u7x1 (d19667 v h) b71 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42)
  exact u5x5 h.g18.c2267 b43 b73 b46 b75 b76

theorem d22182 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 68 ∨ v 75 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : ¬ v 2 := u3x0 (d22174 v h) b3 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u5x0 (d22179 v h) b68 b75 b3 b189
  have b76 : ¬ v 76 := u4x0 (d16438 v h) b115 b17 (neg2 b74)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b21 : v 21 := u4x0 (d22178 v h) b75 b3 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b8 : ¬ v 8 := u5x0 (d22130 v h) (neg2 b7) (neg2 b6) b3 b189
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b20 : ¬ v 20 := u4x2 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b21)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b196 : ¬ v 196 := u3x0 (d16810 v h) (neg2 b106) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b5 : ¬ v 5 := u15x0 (d22180 v h) (neg2 b77) b80 b8 (neg2 b11) (neg2 b39) b72 (neg2 b84) (neg2 b9) (neg2 b21) b196 (neg2 b6) (neg2 b74) b2 b69
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b10 : v 10 := u5x1 h.g10.c1099 b3 (neg2 b70) b14 b68
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b71 : v 71 := u8x0 (d22181 v h) (neg2 b35) (neg2 b41) b72 b76 b75 (neg2 b34) b69
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  exact u7x7 (d22019 v h) (neg2 b9) (neg2 b11) (neg2 b10) b230 b194 b122 b80

theorem d22183 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 75 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b2 : ¬ v 2 := u3x0 (d22174 v h) b3 b189
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b21 : v 21 := u4x0 (d22178 v h) b75 b3 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b115 : ¬ v 115 := u5x0 (d22179 v h) b68 b75 b3 b189
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b76 : ¬ v 76 := u4x0 (d16438 v h) b115 b17 (neg2 b74)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b4 : v 4 := u5x0 (d22182 v h) b68 b75 b3 b189
  have b10 : ¬ v 10 := u6x1 (d19692 v h) (neg2 b6) (neg2 b4) (neg2 b34) b189 b153
  have b14 : ¬ v 14 := u4x1 h.g3.c264 (neg2 b4) (neg2 b34) (neg2 b39)
  exact u5x5 h.g10.c1099 b3 b10 (neg2 b70) b14 b68

theorem d22184 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 68 ∨ ¬ v 9 ∨ ¬ v 21 ∨ v 75 ∨ ¬ v 34 ∨ v 2 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b156 : v 156 := u6x1 (d18890 v h) (neg2 b68) b71 b2 b3 (neg2 b70)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u3x0 (d21888 v h) (neg2 b68) b111
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b42 : v 42 := u7x3 (d20970 v h) b3 b10 (neg2 b9) (neg2 b68) b2 (neg2 b115)
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  have b48 : ¬ v 48 := u7x1 (d19126 v h) (neg2 b42) b37 (neg2 b34) b67 b66 (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b44 : v 44 := u5x0 h.g19.c2404 b45 b46 b79 b48
  have b43 : v 43 := u5x0 h.g18.c2323 b45 b46 b75 b48
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d22185 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 87 ∨ v 71 ∨ v 67 ∨ v 37 ∨ ¬ v 34 ∨ v 66 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b42 : v 42 := u7x1 (d19667 v h) b71 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b48 : ¬ v 48 := u7x1 (d19126 v h) (neg2 b42) b37 (neg2 b34) b67 b66 (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42)
  exact u5x5 h.g18.c2272 b43 b73 b46 (neg2 b87) b48

theorem d22186 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr z))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b2 : ¬ v 2 := u3x0 (d22174 v h) b3 b189
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b21 : v 21 := u4x0 (d22178 v h) b75 b3 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b68 : v 68 := u4x0 (d22183 v h) b75 b3 b189
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b4 : ¬ v 4 := u4x2 (d19693 v h) (neg2 b68) b71 b2
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b156 : v 156 := u6x1 (d18890 v h) (neg2 b68) b71 b2 b3 (neg2 b70)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u3x0 (d21888 v h) (neg2 b68) b111
  have b8 : ¬ v 8 := u5x0 (d22130 v h) (neg2 b7) (neg2 b6) b3 b189
  have b5 : ¬ v 5 := u8x0 (d22184 v h) (neg2 b68) (neg2 b9) (neg2 b21) b75 (neg2 b34) b2 b3
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b72 : v 72 := u10x0 (d22185 v h) (neg2 b35) (neg2 b41) (neg2 b87) b71 b67 b37 (neg2 b34) b66 b69
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b194 : ¬ v 194 := u5x2 (d11181 v h) b4 (neg2 b72) b3 b12
  have b230 : v 230 := u7x0 (d21867 v h) (neg2 b7) (neg2 b11) b194 b12 b8 b122
  have b364 : ¬ v 364 := u3x0 h.g54.c7284 (neg2 b230) b4
  have b307 : v 307 := u5x1 (d18693 v h) b4 (neg2 b230) b3 (neg2 b70)
  have b363 : v 363 := u6x4 (d17066 v h) b4 (neg2 b158) (neg2 b72) b364 b361
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  exact u3x3 h.g54.c7280 (neg2 b363) (neg2 b212) b12

theorem d22187 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr z))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b75 : v 75 := u3x0 (d22186 v h) b3 b189
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b2 : ¬ v 2 := u3x0 (d22174 v h) b3 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b76 : ¬ v 76 := u4x3 (d20548 v h) b17 (neg2 b75) b3
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b67 : v 67 := u6x1 (d20422 v h) (neg2 b34) b68 b17 b33 b66
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b157 : v 157 := u9x1 (d18074 v h) b2 b153 (neg2 b70) (neg2 b39) (neg2 b14) b156 b154 b189
  have b27 : ¬ v 27 := u7x4 (d12376 v h) b71 b2 b72 b26 (neg2 b5) b69
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b42 : ¬ v 42 := u5x0 (d21653 v h) b79 (neg2 b34) b80 (neg2 b21)
  exact u7x7 (d19667 v h) b71 b42 b72 (neg2 b41) b26 b69 (neg2 b25)

theorem d22188 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 33 ∨ ¬ v 116 ∨ ¬ v 34 ∨ v 2 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b67 : v 67 := u6x1 (d20422 v h) (neg2 b34) b68 b17 b33 b66
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  exact u9x9 (d19403 v h) b157 (neg2 b4) b156 b33 (neg2 b34) b2 b41 b3 b101

theorem d22189 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 77 ∨ v 8 ∨ v 80 ∨ ¬ v 6 ∨ ¬ v 39 ∨ ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 21 ∨ v 72 ∨ ¬ v 84 ∨ v 76 ∨ v 2 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b71 : ¬ v 71 := u5x3 h.g12.c1267 b8 b10 b12 b80
  have b79 : v 79 := u5x3 h.g12.c1264 b8 b10 b12 b80
  have b27 : ¬ v 27 := u7x4 (d12376 v h) b71 b2 b72 b26 (neg2 b5) b69
  have b74 : v 74 := u5x2 h.g14.c1683 b27 b73 (neg2 b79) b76
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  exact u15x15 (d22180 v h) (neg2 b5) (neg2 b77) b80 b8 (neg2 b11) (neg2 b39) b72 (neg2 b84) (neg2 b9) (neg2 b21) b196 (neg2 b6) (neg2 b74) b2 b69

theorem d22190 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 196 ∨ v 197 ∨ v 233 ∨ ¬ v 35 ∨ v 5 ∨ ¬ v 88 ∨ ¬ v 41 ∨ v 22 ∨ v 72 ∨ ¬ v 34 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b42 : v 42 := u7x1 (d19667 v h) b71 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42)
  exact u8x8 (d18181 v h) (neg2 b88) b46 b43 b22 b5 b233 b197 b196

theorem d22191 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr z))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b2 : ¬ v 2 := u3x0 (d22174 v h) b3 b189
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b75 : v 75 := u3x0 (d22186 v h) b3 b189
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b76 : ¬ v 76 := u4x3 (d20548 v h) b17 (neg2 b75) b3
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b41 : v 41 := u6x0 (d22188 v h) b33 (neg2 b116) (neg2 b34) b2 b3
  have b6 : v 6 := u3x0 (d22187 v h) b3 b189
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b67 : v 67 := u6x1 (d20422 v h) (neg2 b34) b68 b17 b33 b66
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b20 : ¬ v 20 := u4x2 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b21)
  have b8 : ¬ v 8 := u5x0 (d22130 v h) (neg2 b7) (neg2 b6) b3 b189
  have b77 : v 77 := u5x1 h.g13.c1439 b20 b78 (neg2 b75) b80
  have b5 : ¬ v 5 := u14x0 (d22189 v h) (neg2 b77) b8 b80 (neg2 b6) (neg2 b39) (neg2 b9) (neg2 b11) (neg2 b21) b72 (neg2 b84) b76 b2 b69
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b196 : ¬ v 196 := u3x0 (d16810 v h) (neg2 b106) b101
  have b10 : v 10 := u5x1 h.g10.c1099 b3 (neg2 b70) b14 b68
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b71 : v 71 := u12x0 (d22190 v h) b196 b197 b233 (neg2 b35) b5 (neg2 b88) (neg2 b41) b22 b72 (neg2 b34) b69
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  exact u7x7 (d21867 v h) b230 (neg2 b7) (neg2 b11) b194 b12 b8 b122

theorem d22192 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr z)
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b2 : ¬ v 2 := u3x0 (d22174 v h) b3 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b75 : v 75 := u3x0 (d22186 v h) b3 b189
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b76 : ¬ v 76 := u4x3 (d20548 v h) b17 (neg2 b75) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b6 : v 6 := u3x0 (d22187 v h) b3 b189
  have b4 : v 4 := u3x0 (d22191 v h) b3 b189
  have b10 : ¬ v 10 := u6x1 (d19692 v h) (neg2 b6) (neg2 b4) (neg2 b34) b189 b153
  have b14 : ¬ v 14 := u4x1 h.g3.c264 (neg2 b4) (neg2 b34) (neg2 b39)
  exact u5x5 h.g10.c1099 b3 b10 (neg2 b70) b14 b68

theorem d22193 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 76 ∨ v 19 ∨ v 182 ∨ v 20 ∨ v 34 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b365 : ¬ v 365 := u1x0 (d21929 v h) 
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b163 : ¬ v 163 := u6x1 (d17895 v h) b19 b161 b85 (neg2 b74) (neg2 b76)
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b366 : ¬ v 366 := u2x0 h.g54.c7299 b184
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b240 : v 240 := u5x4 h.g36.c4591 b26 b34 (neg2 b158) b204
  exact u6x6 (d17071 v h) (neg2 b240) b20 b367 b365 (neg2 b76) b366

theorem d22195 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 5 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 83 ∨ v 162 ∨ v 234 ∨ ¬ v 13 ∨ v 143 ∨ v 251 ∨ v 215 ∨ v 27 ∨ v 160 ∨ v 250 ∨ v 214 ∨ v 142 ∨ ¬ v 77 ∨ v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b161 : v 161 := u6x3 (d17172 v h) (neg2 b77) b27 (neg2 b163) b162 b160
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b31 : v 31 := u9x0 (d19637 v h) b143 b215 b251 b180 b250 b214 (neg2 b77) b142
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b235 : ¬ v 235 := u5x2 (d17275 v h) (neg2 b77) b27 b233 b234
  exact u5x5 h.g43.c5982 b23 b39 b47 b199 b235

theorem d22196 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 41 ∨ v 4 ∨ ¬ v 77 ∨ v 75 ∨ ¬ v 21 ∨ ¬ v 2 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b30 : ¬ v 30 := u8x3 (d16753 v h) (neg2 b41) (neg2 b88) b75 (neg2 b25) (neg2 b6) b73 (neg2 b3)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  exact u5x5 h.g14.c1647 b26 (neg2 b77) b30 (neg2 b79) b72

theorem d22197 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 4 ∨ v 19 ∨ v 182 ∨ ¬ v 77 ∨ v 23 ∨ v 20 ∨ v 34 ∨ v 75 ∨ ¬ v 21 ∨ ¬ v 2 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b142 : ¬ v 142 := u3x0 h.g25.c3386 (neg2 b74) b23
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b13 : v 13 := u6x5 (d15274 v h) (neg2 b76) b250 b214 b178 b23
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b41 : v 41 := u7x0 (d22193 v h) (neg2 b76) b19 b182 b20 b34 (neg2 b74)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b157 : ¬ v 157 := u8x0 (d22196 v h) (neg2 b41) b4 (neg2 b77) b75 (neg2 b21) (neg2 b2) (neg2 b3)
  have b158 : ¬ v 158 := u7x0 (d19101 v h) b156 b154 (neg2 b41) b157 (neg2 b3) b101
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b5 : ¬ v 5 := u18x1 (d22195 v h) (neg2 b261) b43 (neg2 b41) (neg2 b83) b162 b234 (neg2 b13) b143 b251 b215 b27 b160 b250 b214 b142 (neg2 b77) b23
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b161 : v 161 := u5x2 (d17168 v h) b5 (neg2 b163) b162 b160
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b31 : v 31 := u9x0 (d19637 v h) b143 b215 b251 b180 b250 b214 (neg2 b77) b142
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d22198 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 6 ∨ v 75 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b57 : ¬ v 57 := u7x2 (d17876 v h) (neg2 b25) b75 b76 (neg2 b6) b73 (neg2 b3)
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  exact u8x8 (d16757 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)

theorem d22199 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 34 ∨ v 75 ∨ ¬ v 2 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b21 : v 21 := u4x0 (d22091 v h) (neg2 b2) b189 (neg2 b3)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b20 : ¬ v 20 := u5x1 (d20685 v h) (neg2 b21) b153 b189 (neg2 b2)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b77 : v 77 := u5x1 h.g13.c1444 b20 b78 b23 b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b19 : ¬ v 19 := u4x0 (d22062 v h) (neg2 b37) (neg2 b21) (neg2 b2)
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b76 : v 76 := u4x0 (d22198 v h) (neg2 b6) b75 (neg2 b3)
  have b41 : v 41 := u7x0 (d22193 v h) (neg2 b76) b19 b182 b20 b34 (neg2 b74)
  have b4 : v 4 := u12x1 (d22197 v h) (neg2 b76) b19 b182 (neg2 b77) b23 b20 b34 b75 (neg2 b21) (neg2 b2) (neg2 b3)
  have b42 : ¬ v 42 := u4x3 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41)
  have b10 : ¬ v 10 := u3x0 (d20425 v h) (neg2 b21) (neg2 b4)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b79 : ¬ v 79 := u5x4 (d17743 v h) b19 b5 b27 (neg2 b76)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u5x2 (d21625 v h) b79 (neg2 b2) (neg2 b21) b26
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b30 : v 30 := u5x2 h.g15.c1726 b27 (neg2 b77) b75 (neg2 b80)
  have b31 : v 31 := u5x1 (d15062 v h) b23 (neg2 b74) (neg2 b80) (neg2 b77)
  have b8 : ¬ v 8 := u4x3 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b69 : ¬ v 69 := u5x1 (d17373 v h) b8 b110 b111 b112
  have b72 : ¬ v 72 := u5x4 h.g12.c1256 b8 b10 (neg2 b70) b79
  exact u5x5 h.g17.c2192 b42 b69 b46 b47 b72

theorem d22200 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 75 ∨ ¬ v 2 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b153 : v 153 := u5x0 (d22199 v h) b34 b75 (neg2 b2) b189
  have b6 : v 6 := u5x1 (d22099 v h) (neg2 b153) b34 (neg2 b2) (neg2 b3)
  have b76 : v 76 := u4x0 (d22198 v h) (neg2 b6) b75 (neg2 b3)
  have b7 : v 7 := u4x2 (d22108 v h) (neg2 b76) (neg2 b153) b34
  have b20 : v 20 := u6x3 (d22104 v h) (neg2 b74) (neg2 b76) (neg2 b153) (neg2 b6) (neg2 b3)
  exact u3x3 (d20413 v h) (neg2 b7) (neg2 b20) (neg2 b2)

theorem d22201 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 2 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr z))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b365 : ¬ v 365 := u1x0 (d21929 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b21 : v 21 := u4x0 (d22091 v h) (neg2 b2) b189 (neg2 b3)
  have b34 : v 34 := u4x0 (d22200 v h) b75 (neg2 b2) b189
  have b153 : v 153 := u4x0 (d22116 v h) b189 (neg2 b2) (neg2 b34)
  have b19 : ¬ v 19 := u3x0 (d21832 v h) (neg2 b34) (neg2 b2)
  have b24 : ¬ v 24 := u5x0 (d21686 v h) (neg2 b34) (neg2 b2) (neg2 b21) b189
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7300 (neg2 b153) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b256 : ¬ v 256 := u6x0 (d22117 v h) b311 b339 b24 b338 b310
  have b76 : ¬ v 76 := u5x3 (d17069 v h) b256 b367 b365 b366
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b6 : v 6 := u4x0 (d22118 v h) b76 (neg2 b153) b33
  exact u4x4 (d22198 v h) b76 (neg2 b6) b75 (neg2 b3)

theorem d22202 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 27 ∨ v 192 ∨ v 120 ∨ v 228 ∨ v 156 ∨ v 229 ∨ v 193 ∨ v 157 ∨ ¬ v 70 ∨ ¬ v 77 ∨ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d22203 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 79 ∨ v 157 ∨ v 106 ∨ v 148 ∨ ¬ v 15 ∨ v 254 ∨ v 218 ∨ v 182 ∨ ¬ v 116 ∨ v 161 ∨ v 101 ∨ ¬ v 77 ∨ v 255 ∨ v 183 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b32 : v 32 := u8x3 (d21943 v h) (neg2 b77) b218 b254 b184 b255 b148 (neg2 b79)
  have b86 : v 86 := u7x0 (d20791 v h) b161 b162 b157 b156 b85 b17
  have b5 : ¬ v 5 := u4x0 h.g0.c74 (neg2 b15) (neg2 b27) (neg2 b32)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  exact u5x5 h.g17.c2150 b41 b45 (neg2 b86) b67 b68

theorem d22204 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 34 ∨ ¬ v 2 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b75 : v 75 := u3x0 (d22201 v h) (neg2 b2) b189
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b21 : v 21 := u4x0 (d22091 v h) (neg2 b2) b189 (neg2 b3)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b153 : ¬ v 153 := u5x0 (d22099 v h) b6 b34 (neg2 b2) (neg2 b3)
  have b20 : ¬ v 20 := u5x1 (d20685 v h) (neg2 b21) b153 b189 (neg2 b2)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b76 : ¬ v 76 := u5x0 (d22094 v h) (neg2 b75) b153 (neg2 b2) b189
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b77 : v 77 := u5x1 h.g13.c1441 b20 b78 (neg2 b75) b24
  have b19 : ¬ v 19 := u4x0 (d22062 v h) (neg2 b37) (neg2 b21) (neg2 b2)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b74 : v 74 := u6x1 (d18037 v h) (neg2 b25) b76 b6 b17 (neg2 b3)
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b146 : ¬ v 146 := u3x0 h.g25.c3411 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b15 : v 15 := u4x3 (d10805 v h) b24 (neg2 b74) (neg2 b75)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b80 : ¬ v 80 := u5x3 (d15062 v h) b23 b31 (neg2 b74) (neg2 b77)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b4 : v 4 := u13x0 (d22202 v h) (neg2 b27) b192 b120 b228 b156 b229 b193 b157 (neg2 b70) (neg2 b77) b6 (neg2 b3)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b8 : ¬ v 8 := u4x3 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4)
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b69 : ¬ v 69 := u5x1 (d17373 v h) b8 b110 b111 b112
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b12 : ¬ v 12 := u4x0 h.g3.c278 (neg2 b14) (neg2 b38) (neg2 b39)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b41 : v 41 := u16x0 (d22203 v h) (neg2 b79) b157 b106 b148 (neg2 b15) b254 b218 b182 (neg2 b116) b161 b101 (neg2 b77) b255 b183 (neg2 b21)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  have b72 : v 72 := u7x0 (d21487 v h) b47 b42 (neg2 b41) (neg2 b79) b69 b26
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b175 : ¬ v 175 := u3x0 h.g27.c3600 (neg2 b72) b12
  exact u10x10 (d11506 v h) (neg2 b77) b138 b210 b174 b246 b175 b211 b139 b247 b30

theorem d22205 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 178 ∨ ¬ v 116 ∨ v 160 ∨ v 19 ∨ ¬ v 77 ∨ v 20 ∨ v 27 ∨ v 34 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b337 : ¬ v 337 := u1x0 (d21928 v h) 
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b163 : ¬ v 163 := u6x2 (d17172 v h) (neg2 b77) b27 b161 b162 b160
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b240 : v 240 := u5x4 h.g36.c4591 b26 b34 (neg2 b158) b204
  exact u6x6 (d17024 v h) (neg2 b240) b20 b337 b338 b339 (neg2 b75)

theorem d22207 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 43 ∨ ¬ v 41 ∨ v 148 ∨ v 254 ∨ v 218 ∨ v 81 ∨ v 160 ∨ v 124 ∨ v 161 ∨ v 233 ∨ v 125 ∨ ¬ v 77 ∨ v 255 ∨ v 24 ∨ v 27 ∨ ¬ v 21 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b162 : v 162 := u6x4 (d17172 v h) (neg2 b77) b27 (neg2 b163) b161 b160
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b235 : ¬ v 235 := u5x2 (d17275 v h) (neg2 b77) b27 b233 b234
  have b32 : v 32 := u8x3 (d21943 v h) (neg2 b77) b218 b254 b184 b255 b148 (neg2 b79)
  have b48 : v 48 := u5x2 h.g44.c6253 b24 b127 b199 b235
  exact u4x4 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41) (neg2 b48)

theorem d22208 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 34 ∨ ¬ v 2 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b6 : v 6 := u4x0 (d22204 v h) b34 (neg2 b2) b189
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b75 : v 75 := u3x0 (d22201 v h) (neg2 b2) b189
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b21 : v 21 := u4x0 (d22091 v h) (neg2 b2) b189 (neg2 b3)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b20 : ¬ v 20 := u5x1 (d20685 v h) (neg2 b21) b153 b189 (neg2 b2)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b76 : ¬ v 76 := u5x0 (d22094 v h) (neg2 b75) b153 (neg2 b2) b189
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b77 : v 77 := u5x1 h.g13.c1441 b20 b78 (neg2 b75) b24
  have b19 : ¬ v 19 := u4x0 (d22062 v h) (neg2 b37) (neg2 b21) (neg2 b2)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b146 : ¬ v 146 := u3x0 h.g25.c3411 (neg2 b74) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b41 : v 41 := u10x0 (d22205 v h) b178 (neg2 b116) b160 b19 (neg2 b77) b20 b27 b34 (neg2 b75)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b261 : ¬ v 261 := u18x0 (d22207 v h) b43 (neg2 b41) b148 b254 b218 b81 b160 b124 b161 b233 b125 (neg2 b77) b255 b24 b27 (neg2 b21) (neg2 b2)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : v 156 := u7x1 (d19101 v h) (neg2 b158) b154 (neg2 b41) b157 (neg2 b3) b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b80 : v 80 := u5x2 (d21625 v h) b79 (neg2 b2) (neg2 b21) b26
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  exact u12x12 (d21446 v h) b107 b125 b161 b197 b162 b126 b198 b27 b19 b111 b81 b101

theorem d22209 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 153 ∨ ¬ v 6 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u4x2 (d22108 v h) (neg2 b76) (neg2 b153) b34
  have b20 : v 20 := u6x2 (d22105 v h) (neg2 b76) (neg2 b153) (neg2 b6) (neg2 b3) b34
  exact u3x3 (d20413 v h) (neg2 b7) (neg2 b20) (neg2 b2)

theorem d22210 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 2 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr z))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b75 : v 75 := u3x0 (d22201 v h) (neg2 b2) b189
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b6 : v 6 := u4x0 (d22204 v h) b34 (neg2 b2) b189
  have b153 : v 153 := u4x0 (d22208 v h) b34 (neg2 b2) b189
  have b76 : ¬ v 76 := u6x0 (d22209 v h) (neg2 b153) (neg2 b6) b34 (neg2 b2) (neg2 b3)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  exact u6x6 (d17569 v h) (neg2 b74) b151 b115 b33 (neg2 b153) b17

theorem d22211 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 189 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b365 : ¬ v 365 := u1x0 (d21929 v h) 
  have b21 : v 21 := u4x0 (d22091 v h) (neg2 b2) b189 (neg2 b3)
  have b75 : v 75 := u3x0 (d22201 v h) (neg2 b2) b189
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b34 : v 34 := u3x0 (d22210 v h) (neg2 b2) b189
  have b153 : v 153 := u4x0 (d22116 v h) b189 (neg2 b2) (neg2 b34)
  have b19 : ¬ v 19 := u3x0 (d21832 v h) (neg2 b34) (neg2 b2)
  have b24 : ¬ v 24 := u5x0 (d21686 v h) (neg2 b34) (neg2 b2) (neg2 b21) b189
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7300 (neg2 b153) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b256 : ¬ v 256 := u6x0 (d22117 v h) b311 b339 b24 b338 b310
  have b76 : ¬ v 76 := u5x3 (d17069 v h) b256 b367 b365 b366
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b6 : v 6 := u4x0 (d22118 v h) b76 (neg2 b153) b33
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  exact u6x6 (d17569 v h) (neg2 b74) b151 b115 b33 (neg2 b153) b17

theorem d22212 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 112 ∨ ¬ v 76 ∨ ¬ v 9 ∨ v 6 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b2 : ¬ v 2 := u3x0 (d22211 v h) b189 (neg2 b3)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b5 : v 5 := u7x0 (d20546 v h) (neg2 b34) b160 b124 b196 b106 (neg2 b76)
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b131 : ¬ v 131 := u3x0 h.g24.c3319 (neg2 b76) b20
  have b77 : v 77 := u5x1 h.g13.c1440 b20 b78 (neg2 b75) (neg2 b76)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b52 : v 52 := u5x1 (d17372 v h) (neg2 b89) b110 b111 b112
  have b27 : v 27 := u7x1 (d18019 v h) b19 (neg2 b77) (neg2 b199) b196 (neg2 b75) (neg2 b76)
  have b8 : ¬ v 8 := u4x1 h.g3.c311 (neg2 b3) (neg2 b49) (neg2 b52)
  have b28 : ¬ v 28 := u4x1 h.g6.c563 (neg2 b25) (neg2 b49) (neg2 b52)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b132 : ¬ v 132 := u6x5 (d17123 v h) (neg2 b77) b28 b131 b130 b129
  exact u7x7 (d20461 v h) b168 b29 b204 (neg2 b158) b26 b132 (neg2 b21)

theorem d22213 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr z))
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b2 : ¬ v 2 := u3x0 (d22211 v h) b189 (neg2 b3)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  exact u6x6 (d20591 v h) b153 b189 b37 b36 (neg2 b21) (neg2 b20)

theorem d22214 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 153 ∨ v 6 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b20 : ¬ v 20 := u3x0 (d22213 v h) b153 b189
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b2 : ¬ v 2 := u3x0 (d22211 v h) b189 (neg2 b3)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b112 : ¬ v 112 := u8x1 (d21069 v h) (neg2 b76) (neg2 b34) b66 b153 (neg2 b75) b17 b189
  exact u6x6 (d22212 v h) b20 b112 (neg2 b76) (neg2 b9) b6 b189

theorem d22215 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 6 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr z))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b2 : ¬ v 2 := u3x0 (d22211 v h) b189 (neg2 b3)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b20 : ¬ v 20 := u3x0 (d22213 v h) b153 b189
  have b76 : ¬ v 76 := u4x0 (d22214 v h) b153 b6 b189
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b74 : v 74 := u6x1 (d18037 v h) (neg2 b25) b76 b6 b17 (neg2 b3)
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b157 : v 157 := u9x1 (d18074 v h) b2 b153 (neg2 b70) (neg2 b39) (neg2 b14) b156 b154 b189
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b331 : ¬ v 331 := u2x0 h.g51.c7009 b216
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b77 : v 77 := u5x1 h.g13.c1439 b20 b78 (neg2 b75) b80
  have b252 : v 252 := u4x0 (d17006 v h) (neg2 b67) b330 b331
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b251 : v 251 := u5x3 (d17306 v h) (neg2 b77) b31 (neg2 b252) b250
  exact u3x3 h.g33.c4093 (neg2 b251) (neg2 b88) b47

theorem d22216 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 6 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr z))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b153 : v 153 := u3x0 (d22215 v h) b6 b189
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b2 : ¬ v 2 := u3x0 (d22211 v h) b189 (neg2 b3)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : v 86 := u4x0 (d17160 v h) (neg2 b153) b152 b151
  have b33 : v 33 := u5x0 (d17167 v h) (neg2 b82) (neg2 b153) b152 b151
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : v 41 := u4x2 (d17108 v h) b116 b115 (neg2 b86)
  exact u4x4 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41) (neg2 b42)

theorem d22217 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr z)
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b153 : v 153 := u3x0 (d22215 v h) b6 b189
  have b76 : ¬ v 76 := u3x0 (d22216 v h) b6 b189
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  exact u4x4 (d22118 v h) b6 b76 (neg2 b153) b33

theorem d22218 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 157 ∨ ¬ v 40 ∨ ¬ v 115 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b2 : ¬ v 2 := u3x0 (d22211 v h) b189 (neg2 b3)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b42 : ¬ v 42 := u7x0 (d21691 v h) (neg2 b40) b67 (neg2 b34) b66 b41 (neg2 b21)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  exact u5x5 (d16887 v h) b86 b157 b156 (neg2 b158) b154

theorem d22219 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 107 ∨ ¬ v 76 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b20 : ¬ v 20 := u3x0 (d22213 v h) b153 b189
  have b112 : ¬ v 112 := u3x0 h.g22.c3187 (neg2 b76) b20
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b2 : ¬ v 2 := u3x0 (d22211 v h) b189 (neg2 b3)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b6 : v 6 := u2x0 (d22217 v h) b189
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : ¬ v 33 := u6x1 (d17513 v h) (neg2 b6) b153 b189 (neg2 b70) (neg2 b3)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b40 : v 40 := u5x4 h.g15.c1821 b33 b37 b66 (neg2 b83)
  have b41 : v 41 := u5x0 (d22218 v h) b157 (neg2 b40) (neg2 b115) b189
  have b156 : v 156 := u7x1 (d19101 v h) (neg2 b158) b154 (neg2 b41) b157 (neg2 b3) b101
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b77 : v 77 := u5x4 (d18740 v h) (neg2 b156) b110 b26 b43
  have b84 : ¬ v 84 := u5x4 h.g15.c1820 b33 b37 b66 (neg2 b83)
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b196 : ¬ v 196 := u3x0 (d16810 v h) (neg2 b106) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b235 : ¬ v 235 := u5x2 (d17275 v h) (neg2 b77) b27 b233 b234
  have b161 : v 161 := u12x2 (d21446 v h) b107 b125 b197 b162 b126 b198 b27 b19 b111 b81 b101
  have b199 : ¬ v 199 := u6x3 (d17228 v h) (neg2 b77) b27 b196 b198 b197
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d22220 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 9 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr z))
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b2 : ¬ v 2 := u3x0 (d22211 v h) b189 (neg2 b3)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b5 : v 5 := u3x2 (d20431 v h) (neg2 b34) (neg2 b19)
  exact u4x4 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b19) (neg2 b21)

theorem d22221 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 235 ∨ v 197 ∨ ¬ v 77 ∨ v 74 ∨ v 79 ∨ v 198 ∨ v 116 ∨ v 33 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b6 : v 6 := u2x0 (d22217 v h) b189
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b2 : ¬ v 2 := u3x0 (d22211 v h) b189 (neg2 b3)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u4x2 (d8011 v h) b17 b235 b41
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b196 : v 196 := u6x2 (d17228 v h) (neg2 b77) b27 (neg2 b199) b198 b197
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b80 : v 80 := u5x3 (d21660 v h) (neg2 b50) b79 (neg2 b34) (neg2 b21)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b67 : ¬ v 67 := u5x0 (d19061 v h) b116 b2 b41 b157
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b56 : v 56 := u5x4 h.g19.c2591 b51 b73 (neg2 b90) b55
  exact u4x4 h.g7.c657 (neg2 b34) (neg2 b40) (neg2 b50) (neg2 b56)

theorem d22222 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr z))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b2 : ¬ v 2 := u3x0 (d22211 v h) b189 (neg2 b3)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b19 : ¬ v 19 := u3x0 (d22220 v h) (neg2 b9) b189
  have b6 : v 6 := u2x0 (d22217 v h) b189
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : ¬ v 33 := u6x1 (d17513 v h) (neg2 b6) b153 b189 (neg2 b70) (neg2 b3)
  have b20 : ¬ v 20 := u3x0 (d22213 v h) b153 b189
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b112 : ¬ v 112 := u3x0 h.g22.c3187 (neg2 b76) b20
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b107 : v 107 := u5x1 (d22219 v h) b19 (neg2 b76) b153 b189
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b74 : ¬ v 74 := u4x3 (d16437 v h) (neg2 b76) (neg2 b75) b17
  have b77 : v 77 := u5x1 h.g13.c1440 b20 b78 (neg2 b75) (neg2 b76)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b235 : ¬ v 235 := u5x2 (d17275 v h) (neg2 b77) b27 b233 b234
  have b41 : v 41 := u10x0 (d22221 v h) b235 b197 (neg2 b77) b74 b79 b198 b116 b33 b189
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b157 : v 157 := u6x3 (d18009 v h) b2 b156 b101 (neg2 b41) (neg2 b3)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b47 : v 47 := u5x3 h.g18.c2256 b43 b73 b74 (neg2 b88)
  have b36 : v 36 := u5x0 h.g17.c2059 b37 b78 b79 b80
  have b39 : v 39 := u5x3 h.g15.c1831 b33 b37 (neg2 b82) b68
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b41) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  exact u6x6 (d15274 v h) (neg2 b76) b250 b214 b178 b23 b13

theorem d22223 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr z))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b2 : ¬ v 2 := u3x0 (d22211 v h) b189 (neg2 b3)
  have b6 : v 6 := u2x0 (d22217 v h) b189
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : ¬ v 33 := u6x1 (d17513 v h) (neg2 b6) b153 b189 (neg2 b70) (neg2 b3)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b76 : ¬ v 76 := u3x0 (d22222 v h) b153 b189
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  have b75 : v 75 := u4x2 (d22198 v h) b76 (neg2 b6) (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b45 : v 45 := u9x1 (d19399 v h) (neg2 b116) b37 (neg2 b42) (neg2 b86) b33 (neg2 b34) b66 b41
  exact u3x3 (d20377 v h) (neg2 b21) (neg2 b45) (neg2 b42)

theorem d22224 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr z)
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b6 : v 6 := u2x0 (d22217 v h) b189
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b2 : ¬ v 2 := u3x0 (d22211 v h) b189 (neg2 b3)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b20 : ¬ v 20 := u3x0 (d22213 v h) b153 b189
  have b33 : ¬ v 33 := u6x1 (d17513 v h) (neg2 b6) b153 b189 (neg2 b70) (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b19 : ¬ v 19 := u3x0 (d22220 v h) (neg2 b9) b189
  have b76 : ¬ v 76 := u3x0 (d22222 v h) b153 b189
  have b75 : v 75 := u4x2 (d22198 v h) b76 (neg2 b6) (neg2 b3)
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b41 : v 41 := u3x0 (d22223 v h) b153 b189
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b157 : v 157 := u6x3 (d18009 v h) b2 b156 b101 (neg2 b41) (neg2 b3)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b77 : v 77 := u5x1 h.g13.c1439 b20 b78 (neg2 b75) b80
  have b199 : ¬ v 199 := u6x3 (d17228 v h) (neg2 b77) b27 b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17275 v h) (neg2 b77) b27 b233 b234
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b35 : v 35 := u9x0 (d21259 v h) b161 b197 (neg2 b77) (neg2 b84) b196 b160 b27 b17
  have b8 : ¬ v 8 := u7x2 (d21248 v h) b235 b199 (neg2 b3) b127 b20 b17
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b10 : v 10 := u5x1 h.g12.c1252 b8 b78 b14 b80
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  exact u8x8 (d18181 v h) (neg2 b88) b46 b43 b22 b5 b233 b197 b196

theorem d22225 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 76 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr z))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b153 : v 153 := u2x0 (d22224 v h) b189
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b6 : v 6 := u2x0 (d22217 v h) b189
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b2 : ¬ v 2 := u3x0 (d22211 v h) b189 (neg2 b3)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 (d16810 v h) (neg2 b106) b101
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b151 : v 151 := u5x4 (d17163 v h) (neg2 b74) b17 (neg2 b153) b152
  have b20 : v 20 := u6x3 (d22104 v h) (neg2 b74) (neg2 b76) (neg2 b153) (neg2 b6) (neg2 b3)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b33 : v 33 := u3x2 h.g25.c3446 (neg2 b151) (neg2 b83)
  have b80 : v 80 := u5x4 h.g17.c2062 b36 b37 b78 (neg2 b83)
  have b111 : ¬ v 111 := u3x0 h.g22.c3180 (neg2 b83) b36
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  exact u6x6 (d17228 v h) (neg2 b77) b27 b196 (neg2 b199) b198 b197

theorem d22226 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr z)
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b153 : v 153 := u2x0 (d22224 v h) b189
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b2 : ¬ v 2 := u3x0 (d22211 v h) b189 (neg2 b3)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b107 : v 107 := u3x0 (d22225 v h) (neg2 b76) b189
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : v 86 := u4x0 (d17160 v h) (neg2 b153) b152 b151
  have b33 : v 33 := u5x0 (d17167 v h) (neg2 b82) (neg2 b153) b152 b151
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : v 41 := u4x2 (d17108 v h) b116 b115 (neg2 b86)
  exact u4x4 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41) (neg2 b42)

theorem d22227 (v : Nat → Prop) (h : Inputs v) : v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected z
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b3 : v 3 := u2x0 (d22192 v h) b189
  have b6 : v 6 := u2x0 (d22217 v h) b189
  have b153 : v 153 := u2x0 (d22224 v h) b189
  have b76 : ¬ v 76 := u2x0 (d22226 v h) b189
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b75 : v 75 := u4x2 (d22198 v h) b76 (neg2 b6) (neg2 b3)
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  exact u5x5 (d17574 v h) (neg2 b75) (neg2 b74) b33 (neg2 b153) b17

theorem d22228 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected z)
  have b189 : v 189 := u1x0 (d22227 v h) 
  exact u2x2 (d16338 v h) (neg2 b189) (neg2 b275)

theorem d22232 (v : Nat → Prop) (h : Inputs v) : v 266 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : ¬ v 266 := fun z => rejected z
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  exact u3x3 (d10849 v h) b17 (neg2 b189) b266

theorem d22233 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected z)
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  exact u3x3 h.g49.c6844 (neg2 b311) (neg2 b189) b17

theorem d22235 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 := by
  apply Classical.byContradiction
  intro rejected
  have b367 : v 367 := Classical.byContradiction (fun z => rejected z)
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  exact u3x3 h.g54.c7308 (neg2 b367) (neg2 b189) b17

theorem d22236 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 := by
  apply Classical.byContradiction
  intro rejected
  have b339 : v 339 := Classical.byContradiction (fun z => rejected z)
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  exact u3x3 h.g51.c7076 (neg2 b339) (neg2 b189) b17

theorem d22238 (v : Nat → Prop) (h : Inputs v) : v 163 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected z
  have b266 : v 266 := u1x0 (d22232 v h) 
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d22239 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected z)
  have b266 : v 266 := u1x0 (d22232 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  exact u3x3 h.g45.c6472 (neg2 b266) (neg2 b153) b17

theorem d22241 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr z)
  have b163 : v 163 := u1x0 (d22238 v h) 
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  exact u5x5 (d22111 v h) b6 (neg2 b2) b34 (neg2 b189) (neg2 b3)

theorem d22242 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 76 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr z))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b266 : v 266 := u1x0 (d22232 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b311 : ¬ v 311 := u1x0 (d22233 v h) 
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b33 : v 33 := u4x0 (d17918 v h) (neg2 b189) (neg2 b76) b17
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b107 : ¬ v 107 := u3x0 (d22107 v h) b116 b34
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b187 : v 187 := u5x3 (d17219 v h) (neg2 b74) b17 b188 (neg2 b189)
  have b95 : ¬ v 95 := u3x1 h.g28.c3680 (neg2 b187) b57
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b21 : v 21 := u3x2 (d22083 v h) (neg2 b76) (neg2 b74)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g28.c3675 (neg2 b187) b3
  have b310 : ¬ v 310 := u3x0 (d22079 v h) (neg2 b266) b261
  have b72 : v 72 := u7x0 (d16240 v h) b69 b71 b34 b26 (neg2 b25) (neg2 b33)
  have b248 : v 248 := u5x0 (d16971 v h) b310 (neg2 b74) b311 b309
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b247 : v 247 := u4x3 (d17297 v h) b93 (neg2 b248) b246
  have b12 : v 12 := u3x2 h.g32.c4064 (neg2 b247) (neg2 b72)
  have b22 : v 22 := u3x2 h.g32.c4065 (neg2 b247) (neg2 b76)
  exact u4x4 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b21) (neg2 b22)

theorem d22243 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 196 ∨ v 160 ∨ v 124 ∨ ¬ v 240 ∨ v 235 ∨ ¬ v 5 ∨ v 197 ∨ v 161 ∨ v 51 ∨ v 43 ∨ v 27 ∨ ¬ v 74 ∨ v 112 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b163 : v 163 := u1x0 (d22238 v h) 
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b311 : ¬ v 311 := u1x0 (d22233 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b153 : ¬ v 153 := u1x0 (d22239 v h) 
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b187 : v 187 := u5x3 (d17219 v h) (neg2 b74) b17 b188 (neg2 b189)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b125 : ¬ v 125 := u3x0 h.g24.c3281 (neg2 b91) b51
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b21 : v 21 := u3x2 (d22083 v h) (neg2 b76) (neg2 b74)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b85 : v 85 := u6x3 (d17895 v h) b19 (neg2 b163) b161 (neg2 b74) (neg2 b76)
  have b77 : ¬ v 77 := u6x0 (d17172 v h) b27 (neg2 b163) b161 b162 b160
  have b20 : v 20 := u6x1 (d16974 v h) (neg2 b240) b310 (neg2 b74) b311 b309
  have b127 : ¬ v 127 := u6x2 (d17118 v h) (neg2 b85) b43 b124 b125 b126
  have b199 : ¬ v 199 := u6x3 (d17231 v h) (neg2 b85) b43 b196 b198 b197
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b53 : ¬ v 53 := u7x0 (d16834 v h) b235 b127 b51 (neg2 b49) b199 b17
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b37 : v 37 := u4x1 (d19513 v h) b53 b153 b9
  exact u4x4 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36) (neg2 b37)

theorem d22244 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr z)
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b163 : v 163 := u1x0 (d22238 v h) 
  have b153 : ¬ v 153 := u1x0 (d22239 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b266 : v 266 := u1x0 (d22232 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b311 : ¬ v 311 := u1x0 (d22233 v h) 
  have b6 : v 6 := u2x0 (d22241 v h) b34
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b33 : v 33 := u4x0 (d17918 v h) (neg2 b189) (neg2 b76) b17
  have b107 : ¬ v 107 := u3x0 (d22107 v h) b116 b34
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b41 : v 41 := u4x0 (d8016 v h) b57 (neg2 b189) b17
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b187 : v 187 := u5x3 (d17219 v h) (neg2 b74) b17 b188 (neg2 b189)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b21 : v 21 := u3x2 (d22083 v h) (neg2 b76) (neg2 b74)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b156 : ¬ v 156 := u5x0 (d18978 v h) (neg2 b49) (neg2 b91) (neg2 b33) (neg2 b83)
  have b3 : v 3 := u3x0 (d22242 v h) (neg2 b76) b34
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b5 : v 5 := u4x3 (d19530 v h) b35 b43 b51
  have b235 : ¬ v 235 := u5x4 h.g38.c4842 b27 b35 (neg2 b163) b51
  have b240 : v 240 := u5x4 h.g38.c4841 b27 b35 (neg2 b163) b51
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b2 : ¬ v 2 := u15x0 (d22243 v h) b196 b160 b124 (neg2 b240) b235 (neg2 b5) b197 b161 b51 b43 b27 (neg2 b74) b112 (neg2 b76)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b50 : v 50 := u4x1 (d19499 v h) b34 b153 b2
  have b157 : v 157 := u6x3 (d18009 v h) b2 b156 b101 (neg2 b41) (neg2 b3)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b53 : ¬ v 53 := u3x0 (d20397 v h) (neg2 b50) (neg2 b21)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b310 : ¬ v 310 := u3x0 (d22079 v h) (neg2 b266) b261
  have b52 : v 52 := u5x0 h.g20.c2712 b53 b78 (neg2 b91) b80
  have b20 : v 20 := u6x1 (d16974 v h) (neg2 b240) b310 (neg2 b74) b311 b309
  exact u3x3 (d20411 v h) (neg2 b50) (neg2 b20) (neg2 b52)

theorem d22245 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 2 ∨ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b76 : ¬ v 76 := u2x0 (d22244 v h) b34
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b71 : ¬ v 71 := u4x0 (d21491 v h) b33 (neg2 b189) b3
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b290 : ¬ v 290 := u3x0 h.g47.c6670 (neg2 b189) b33
  have b82 : ¬ v 82 := u5x2 h.g15.c1852 b34 b69 b71 b72
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b42 : v 42 := u7x1 (d19667 v h) b71 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b58 : ¬ v 58 := u8x0 (d18304 v h) (neg2 b42) (neg2 b43) (neg2 b11) b75 b73 (neg2 b2) b76
  have b50 : ¬ v 50 := u8x0 (d18303 v h) (neg2 b42) (neg2 b43) (neg2 b11) b75 b73 (neg2 b2) b76
  exact u5x5 h.g36.c4599 b26 b34 (neg2 b158) b50 b58

theorem d22246 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr z))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g28.c3686 (neg2 b188) (neg2 b84) b33

theorem d22247 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr z)
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b153 : ¬ v 153 := u1x0 (d22239 v h) 
  have b76 : ¬ v 76 := u2x0 (d22244 v h) b34
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b290 : ¬ v 290 := u3x0 h.g47.c6670 (neg2 b189) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b6 : v 6 := u2x0 (d22241 v h) b34
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b71 : ¬ v 71 := u4x0 (d21491 v h) b33 (neg2 b189) b3
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b82 : ¬ v 82 := u5x2 h.g15.c1852 b34 b69 b71 b72
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b42 : v 42 := u7x1 (d19667 v h) b71 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b75 : ¬ v 75 := u3x0 (d22246 v h) b3 b33
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  have b2 : ¬ v 2 := u4x1 (d22245 v h) b75 b3 b34
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b194 : ¬ v 194 := u4x1 (d16812 v h) b2 b34 b153
  have b50 : v 50 := u4x1 (d19499 v h) b34 b153 b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b51 : ¬ v 51 := u4x3 h.g8.c708 (neg2 b42) (neg2 b43) (neg2 b50)
  have b5 : ¬ v 5 := u4x0 h.g0.c16 (neg2 b11) (neg2 b6) (neg2 b12)
  have b35 : ¬ v 35 := u4x2 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b38)
  exact u4x4 (d19528 v h) b35 b51 b5 b153

theorem d22248 (v : Nat → Prop) (h : Inputs v) : v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected z
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b6 : v 6 := u2x0 (d22241 v h) b34
  have b76 : ¬ v 76 := u2x0 (d22244 v h) b34
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b3 : v 3 := u2x0 (d22247 v h) b34
  have b75 : v 75 := u4x2 (d22198 v h) b76 (neg2 b6) (neg2 b3)
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  exact u5x5 (d17777 v h) (neg2 b75) b33 (neg2 b189) (neg2 b74) b17

theorem d22249 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b34 : v 34 := u1x0 (d22248 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b266 : v 266 := u1x0 (d22232 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b311 : ¬ v 311 := u1x0 (d22233 v h) 
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b33 : v 33 := u4x0 (d17918 v h) (neg2 b189) (neg2 b76) b17
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b41 : v 41 := u4x0 (d8016 v h) b57 (neg2 b189) b17
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b75 : ¬ v 75 := u4x1 (d20548 v h) b17 b3 (neg2 b76)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b58 : v 58 := u5x0 (d22076 v h) b42 (neg2 b41) (neg2 b189) b3
  have b310 : ¬ v 310 := u3x0 (d22079 v h) (neg2 b266) b261
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b21 : v 21 := u3x2 (d22083 v h) (neg2 b76) (neg2 b74)
  have b248 : v 248 := u5x0 (d16971 v h) b310 (neg2 b74) b311 b309
  have b61 : ¬ v 61 := u3x1 (d20406 v h) (neg2 b58) (neg2 b21)
  have b247 : v 247 := u4x3 (d17297 v h) b93 (neg2 b248) b246
  have b96 : v 96 := u2x1 h.g32.c4062 (neg2 b247)
  have b22 : v 22 := u3x2 h.g32.c4065 (neg2 b247) (neg2 b76)
  have b62 : v 62 := u5x2 h.g20.c2810 b57 b61 b67 (neg2 b96)
  exact u3x3 (d20421 v h) (neg2 b22) (neg2 b58) (neg2 b62)

theorem d22250 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b163 : v 163 := u1x0 (d22238 v h) 
  have b365 : ¬ v 365 := u1x0 (d21929 v h) 
  have b367 : ¬ v 367 := u1x0 (d22235 v h) 
  have b311 : ¬ v 311 := u1x0 (d22233 v h) 
  have b339 : ¬ v 339 := u1x0 (d22236 v h) 
  have b275 : ¬ v 275 := u1x0 (d22228 v h) 
  have b153 : ¬ v 153 := u1x0 (d22239 v h) 
  have b266 : v 266 := u1x0 (d22232 v h) 
  have b34 : v 34 := u1x0 (d22248 v h) 
  have b19 : ¬ v 19 := u3x0 (d21832 v h) (neg2 b34) (neg2 b2)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b256 : v 256 := u5x0 (d17069 v h) b367 b365 (neg2 b76) b366
  have b24 : v 24 := u6x3 (d22117 v h) (neg2 b256) b311 b339 b338 b310
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b274 : v 274 := u4x0 (d16909 v h) b275 (neg2 b256) b15
  have b56 : v 56 := u5x3 h.g44.c6134 b15 b40 b153 (neg2 b256)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b21 : v 21 := u3x2 h.g45.c6475 (neg2 b266) (neg2 b172)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b53 : ¬ v 53 := u4x2 h.g5.c473 (neg2 b21) (neg2 b24) (neg2 b56)
  exact u4x4 (d19540 v h) (neg2 b172) b53 b37 b9

theorem d22251 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b266 : v 266 := u1x0 (d22232 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b311 : ¬ v 311 := u1x0 (d22233 v h) 
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b3 : v 3 := u2x0 (d22249 v h) (neg2 b76)
  have b2 : ¬ v 2 := u2x0 (d22250 v h) (neg2 b76)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u3x0 (d22139 v h) (neg2 b3) b66
  have b33 : v 33 := u4x0 (d17918 v h) (neg2 b189) (neg2 b76) b17
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : v 58 := u6x0 (d9168 v h) b356 b328 b384 b57 (neg2 b158)
  have b61 : ¬ v 61 := u3x1 (d20406 v h) (neg2 b58) (neg2 b21)
  have b310 : ¬ v 310 := u3x0 (d22079 v h) (neg2 b266) b261
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b248 : v 248 := u5x0 (d16971 v h) b310 (neg2 b74) b311 b309
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  exact u4x4 (d17297 v h) b93 (neg2 b248) b246 b247

theorem d22252 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected z)
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b34 : v 34 := u1x0 (d22248 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b33 : v 33 := u4x0 (d17918 v h) (neg2 b189) (neg2 b76) b17
  have b2 : ¬ v 2 := u2x0 (d22250 v h) (neg2 b76)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : ¬ v 74 := u2x0 (d22251 v h) (neg2 b76)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b90 : v 90 := u4x0 (d17216 v h) b188 b187 (neg2 b189)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b49 : v 49 := u4x3 (d17109 v h) b116 b115 (neg2 b90)
  exact u4x4 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d22253 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected z)
  have b76 : ¬ v 76 := u1x0 (d22252 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  exact u4x4 (d11400 v h) b76 b73 (neg2 b33) (neg2 b25)

theorem d22254 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected z)
  have b33 : ¬ v 33 := u1x0 (d22253 v h) 
  exact u2x2 (d7928 v h) (neg2 b81) b33

theorem d22255 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected z)
  have b33 : ¬ v 33 := u1x0 (d22253 v h) 
  have b189 : v 189 := u1x0 (d22227 v h) 
  exact u3x3 h.g55.c7366 (neg2 b374) (neg2 b189) b33

end Cached8101.EightSquare
