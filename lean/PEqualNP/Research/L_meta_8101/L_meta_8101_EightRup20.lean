import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup19

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d13947 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b331 : ¬ v 331 := u3x0 h.g51.c7011 (neg2 b194) b2
  have b58 : ¬ v 58 := u6x0 (d13946 v h) (neg2 b194) (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b57 : v 57 := u4x2 (d9143 v h) b58 (neg2 b194) (neg2 b158)
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b63 : v 63 := u5x3 h.g20.c2842 b58 b69 b62 b72
  have b71 : v 71 := u5x3 h.g20.c2836 b58 b69 b62 b72
  have b95 : ¬ v 95 := u5x3 h.g20.c2839 b58 b69 b62 b72
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b252 : ¬ v 252 := u3x1 h.g46.c6559 (neg2 b276) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b332 : ¬ v 332 := u3x0 h.g51.c7022 (neg2 b244) b9
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b68 : ¬ v 68 := u3x1 h.g32.c4038 (neg2 b243) b9
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b14 : ¬ v 14 := u4x1 h.g4.c360 (neg2 b10) (neg2 b61) (neg2 b63)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b37 : ¬ v 37 := u10x0 (d13397 v h) b13 (neg2 b57) b214 b178 (neg2 b63) b115 b114 b250 (neg2 b61)
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b189 : v 189 := u5x3 h.g39.c5153 b9 b37 b153 (neg2 b244)
  have b335 : v 335 := u5x3 h.g51.c7058 (neg2 b71) b333 b334 b336
  exact u3x3 h.g51.c7043 (neg2 b335) (neg2 b189) b3

theorem d13948 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 336 ∨ ¬ v 12 ∨ v 230 ∨ v 58 ∨ v 194 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b41 : v 41 := u5x2 h.g33.c4140 b3 b122 b194 b230
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g4.c359 (neg2 b10) (neg2 b12) (neg2 b61)
  have b63 : v 63 := u5x3 h.g20.c2842 b58 b69 b62 b72
  have b71 : v 71 := u5x3 h.g20.c2836 b58 b69 b62 b72
  have b14 : ¬ v 14 := u4x1 h.g4.c360 (neg2 b10) (neg2 b61) (neg2 b63)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b57 : ¬ v 57 := u4x2 h.g8.c734 (neg2 b41) (neg2 b47) (neg2 b63)
  have b335 : v 335 := u5x3 h.g51.c7058 (neg2 b71) b333 b334 b336
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b6 : v 6 := u3x2 h.g51.c7045 (neg2 b335) (neg2 b199)
  exact u4x4 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59) (neg2 b61)

theorem d13949 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 46 ∨ ¬ v 41 ∨ ¬ v 12 ∨ v 230 ∨ ¬ v 244 ∨ v 9 ∨ v 58 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g8.c732 (neg2 b41) (neg2 b45) (neg2 b61)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b43 : ¬ v 43 := u4x0 h.g8.c743 (neg2 b45) (neg2 b59) (neg2 b61)
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b6 : v 6 := u5x0 h.g37.c4712 b122 b43 (neg2 b199) b230
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b62 : ¬ v 62 := u4x3 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b59)
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b63 : v 63 := u5x3 h.g20.c2842 b58 b69 b62 b72
  exact u4x4 h.g8.c752 (neg2 b45) (neg2 b47) (neg2 b61) (neg2 b63)

theorem d13950 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 9 ∨ v 58 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b194 : ¬ v 194 := u5x0 (d13947 v h) (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b12 : v 12 := u6x3 (d13390 v h) b230 b194 b3 (neg2 b11) (neg2 b1)
  have b41 : v 41 := u5x2 h.g33.c4140 b3 b122 b194 b230
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b45 : ¬ v 45 := u11x0 (d13949 v h) b46 (neg2 b41) (neg2 b12) b230 (neg2 b244) b9 b58 b3 (neg2 b61) (neg2 b1)
  have b10 : v 10 := u5x0 h.g40.c5198 b122 b45 b194 (neg2 b244)
  have b62 : ¬ v 62 := u4x3 h.g4.c359 (neg2 b10) (neg2 b12) (neg2 b61)
  have b336 : v 336 := u9x1 (d13948 v h) (neg2 b10) (neg2 b12) b230 b58 b194 b3 (neg2 b61) (neg2 b1)
  have b63 : v 63 := u5x3 h.g20.c2842 b58 b69 b62 b72
  have b252 : v 252 := u2x1 h.g51.c7050 (neg2 b336)
  have b14 : ¬ v 14 := u4x1 h.g4.c360 (neg2 b10) (neg2 b61) (neg2 b63)
  have b13 : v 13 := u3x2 h.g46.c6559 (neg2 b276) (neg2 b252)
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  exact u4x4 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41) (neg2 b47)

theorem d13951 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ ¬ v 5 ∨ v 194 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b12 : v 12 := u6x3 (d13390 v h) b230 b194 b3 (neg2 b11) (neg2 b1)
  have b41 : v 41 := u5x2 h.g33.c4140 b3 b122 b194 b230
  have b6 : ¬ v 6 := u4x2 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b12)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  exact u5x5 h.g37.c4712 b6 b122 b43 (neg2 b199) b230

theorem d13952 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 10 ∨ ¬ v 96 ∨ ¬ v 71 ∨ ¬ v 63 ∨ ¬ v 5 ∨ v 58 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b198 : v 198 := u5x1 (d13776 v h) (neg2 b73) b196 (neg2 b5) (neg2 b1)
  have b57 : v 57 := u9x0 (d13396 v h) (neg2 b63) (neg2 b10) b3 (neg2 b73) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b59 : v 59 := u3x2 h.g29.c3754 (neg2 b198) (neg2 b96)
  exact u4x4 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57) (neg2 b59)

theorem d13953 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 9 ∨ v 58 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : ¬ v 276 := u7x0 (d13950 v h) b9 b58 (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b5 : v 5 := u3x2 h.g46.c6548 (neg2 b275) (neg2 b199)
  have b93 : ¬ v 93 := u5x0 (d13834 v h) b298 b299 (neg2 b5) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b62 : ¬ v 62 := u5x0 (d13392 v h) (neg2 b5) b58 (neg2 b11) (neg2 b1)
  have b95 : ¬ v 95 := u5x3 h.g20.c2839 b58 b69 b62 b72
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b71 : v 71 := u5x3 h.g20.c2836 b58 b69 b62 b72
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b63 : v 63 := u5x3 h.g20.c2842 b58 b69 b62 b72
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b14 : ¬ v 14 := u4x1 h.g4.c360 (neg2 b10) (neg2 b61) (neg2 b63)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b6 : v 6 := u10x0 (d13952 v h) (neg2 b10) (neg2 b96) (neg2 b71) (neg2 b63) (neg2 b5) b58 b3 (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b225 : ¬ v 225 := u5x0 (d11164 v h) b334 (neg2 b71) b3 b12
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  exact u10x10 (d13397 v h) (neg2 b37) b13 (neg2 b57) b214 b178 (neg2 b63) b115 b114 b250 (neg2 b61)

theorem d13954 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 58 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b194 : ¬ v 194 := u5x0 (d13947 v h) (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : ¬ v 276 := u7x0 (d13950 v h) b9 b58 (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b5 : v 5 := u3x2 h.g46.c6548 (neg2 b275) (neg2 b199)
  have b62 : ¬ v 62 := u5x0 (d13392 v h) (neg2 b5) b58 (neg2 b11) (neg2 b1)
  have b71 : v 71 := u5x3 h.g20.c2836 b58 b69 b62 b72
  have b95 : ¬ v 95 := u5x3 h.g20.c2839 b58 b69 b62 b72
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b230 : v 230 := u6x0 (d13951 v h) (neg2 b5) b194 (neg2 b11) b3 (neg2 b1)
  have b229 : v 229 := u5x4 h.g31.c3954 (neg2 b230) b226 b227 b228
  have b68 : ¬ v 68 := u3x1 h.g31.c3947 (neg2 b229) b2
  have b10 : ¬ v 10 := u7x0 (d13953 v h) b9 b58 (neg2 b11) b3 (neg2 b61) (neg2 b1)
  exact u5x5 h.g10.c1087 b3 b10 b66 (neg2 b71) b68

theorem d13955 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b194 : ¬ v 194 := u5x0 (d13947 v h) (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b9 : v 9 := u6x0 (d13954 v h) b58 (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b5 : ¬ v 5 := u5x1 (d13393 v h) (neg2 b9) b58 (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b62 : ¬ v 62 := u4x3 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b61)
  have b12 : v 12 := u7x2 (d13923 v h) (neg2 b9) b194 b3 (neg2 b11) (neg2 b61) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b63 : v 63 := u5x3 h.g20.c2842 b58 b69 b62 b72
  have b71 : v 71 := u5x3 h.g20.c2836 b58 b69 b62 b72
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c192 (neg2 b9) (neg2 b61) (neg2 b63)
  have b68 : v 68 := u5x4 h.g10.c1087 b3 b10 b66 (neg2 b71)
  exact u4x4 (d13914 v h) b14 (neg2 b68) b13 b2

theorem d13958 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ ¬ v 13 ∨ v 194 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b12 : v 12 := u6x3 (d13390 v h) b230 b194 b3 (neg2 b11) (neg2 b1)
  have b41 : v 41 := u5x2 h.g33.c4140 b3 b122 b194 b230
  have b14 : ¬ v 14 := u4x3 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  exact u5x5 h.g43.c5847 b14 b122 b47 b194 b230

theorem d13959 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 12 ∨ v 276 ∨ ¬ v 13 ∨ v 194 ∨ ¬ v 11 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b14 : ¬ v 14 := u4x3 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b63 : v 63 := u5x4 h.g43.c5849 b14 b122 b47 b194
  have b9 : ¬ v 9 := u4x0 h.g2.c192 (neg2 b13) (neg2 b61) (neg2 b63)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b5 : v 5 := u3x2 h.g46.c6548 (neg2 b275) (neg2 b199)
  have b59 : ¬ v 59 := u4x2 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b63)
  have b6 : ¬ v 6 := u4x2 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b12)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  exact u5x5 h.g37.c4714 b6 b122 b43 (neg2 b199) b59

theorem d13960 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b194 : ¬ v 194 := u5x0 (d13947 v h) (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b58 : v 58 := u5x0 (d13955 v h) (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b230 : v 230 := u6x0 (d13958 v h) (neg2 b13) b194 (neg2 b11) b3 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12)
  have b41 : ¬ v 41 := u8x0 (d13959 v h) (neg2 b12) b276 (neg2 b13) b194 (neg2 b11) (neg2 b61) (neg2 b1)
  have b57 : v 57 := u4x2 (d7986 v h) b3 b41 b194
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b47 : v 47 := u5x2 h.g43.c5849 b14 b122 b194 b63
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b5 : v 5 := u3x2 h.g46.c6548 (neg2 b275) (neg2 b199)
  have b6 : ¬ v 6 := u4x2 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b12)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b43 : ¬ v 43 := u4x2 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b47)
  exact u5x5 h.g37.c4714 b6 b122 b43 (neg2 b199) b59

theorem d13961 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b194 : ¬ v 194 := u5x0 (d13947 v h) (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b58 : v 58 := u5x0 (d13955 v h) (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b230 : v 230 := u6x0 (d13958 v h) (neg2 b13) b194 (neg2 b11) b3 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b360 : ¬ v 360 := u3x0 h.g53.c7251 (neg2 b230) b2
  have b12 : ¬ v 12 := u5x0 (d13960 v h) (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b4 : ¬ v 4 := u8x4 (d13930 v h) (neg2 b230) b12 (neg2 b11) b3 (neg2 b58) (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u7x0 (d13923 v h) b194 b12 b3 (neg2 b11) (neg2 b61) (neg2 b1)
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b6 : v 6 := u3x2 h.g48.c6813 (neg2 b307) (neg2 b199)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b34 : v 34 := u5x1 h.g35.c4430 b2 (neg2 b158) b189 (neg2 b230)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b5 : v 5 := u3x2 h.g46.c6548 (neg2 b275) (neg2 b199)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b359 : ¬ v 359 := u3x0 h.g53.c7246 (neg2 b208) b9
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b225 : v 225 := u5x4 h.g39.c5152 b9 b37 b153 b189
  have b46 : ¬ v 46 := u8x0 (d13936 v h) b360 (neg2 b58) b359 (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b41 : v 41 := u5x2 (d10718 v h) (neg2 b225) b4 b3 b2
  have b62 : v 62 := u5x4 h.g41.c5524 b12 b122 b46 b194
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b63 : ¬ v 63 := u4x3 h.g2.c194 (neg2 b11) (neg2 b13) (neg2 b62)
  exact u5x5 h.g43.c5849 b14 b122 b47 b194 b63

theorem d13962 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 34 ∨ v 14 ∨ ¬ v 10 ∨ v 12 ∨ v 194 ∨ ¬ v 13 ∨ ¬ v 71 ∨ v 3 ∨ ¬ v 61 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b225 : ¬ v 225 := u5x0 (d11164 v h) b334 (neg2 b71) b3 b12
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b189 : ¬ v 189 := u5x0 (d11161 v h) b14 (neg2 b71) b306 b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b230 : v 230 := u5x4 h.g43.c5847 b14 b122 b47 b194
  have b63 : v 63 := u5x4 h.g43.c5849 b14 b122 b47 b194
  have b4 : v 4 := u5x1 (d11202 v h) (neg2 b230) (neg2 b71) b3 b12
  have b9 : ¬ v 9 := u4x0 h.g2.c192 (neg2 b13) (neg2 b61) (neg2 b63)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d13963 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 12 ∨ v 194 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x0 (d13961 v h) b3 (neg2 b61) (neg2 b1)
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : ¬ v 68 := u4x0 (d13560 v h) b12 b11 b2
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b189 : ¬ v 189 := u5x0 (d11161 v h) b14 (neg2 b71) b306 b3
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b225 : ¬ v 225 := u5x0 (d11164 v h) b334 (neg2 b71) b3 b12
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b47 : v 47 := u11x0 (d13962 v h) (neg2 b34) b14 (neg2 b10) b12 b194 (neg2 b13) (neg2 b71) b3 (neg2 b61) b122
  have b41 : ¬ v 41 := u4x2 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b47)
  have b57 : v 57 := u4x2 (d7986 v h) b3 b41 b194
  have b4 : v 4 := u6x2 (d11220 v h) (neg2 b71) b41 b122 b3 b12
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d13964 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 14 ∨ v 12 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x0 (d13961 v h) b3 (neg2 b61) (neg2 b1)
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : ¬ v 68 := u4x0 (d13560 v h) b12 b11 b2
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b63 : ¬ v 63 := u4x3 h.g4.c360 (neg2 b10) (neg2 b14) (neg2 b61)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b4 : v 4 := u6x2 (d11220 v h) (neg2 b71) b41 b122 b3 b12
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  have b47 : ¬ v 47 := u4x3 h.g3.c304 (neg2 b10) (neg2 b14) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b45)
  have b62 : v 62 := u5x2 h.g20.c2842 b58 b69 b63 b72
  have b46 : v 46 := u5x2 h.g17.c2192 b42 b69 b47 b72
  exact u4x4 h.g8.c751 (neg2 b45) (neg2 b46) (neg2 b61) (neg2 b62)

theorem d13965 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 4 ∨ v 9 ∨ ¬ v 10 ∨ v 327 ∨ v 306 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b6 : ¬ v 6 := u4x0 h.g4.c351 (neg2 b10) (neg2 b59) (neg2 b61)
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b225 : v 225 := u5x4 h.g39.c5152 b9 b37 b153 b189
  exact u3x3 h.g48.c6819 (neg2 b308) (neg2 b225) b3

theorem d13966 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 273 ∨ v 12 ∨ v 194 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b248 : ¬ v 248 := u5x4 h.g41.c5523 b12 b122 b46 b194
  have b230 : v 230 := u5x4 h.g41.c5522 b12 b122 b46 b194
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d13967 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 230 ∨ ¬ v 41 ∨ ¬ v 14 ∨ ¬ v 13 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b14)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  exact u5x5 h.g37.c4712 b6 b122 b43 (neg2 b199) b230

theorem d13968 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 41 ∨ ¬ v 14 ∨ v 12 ∨ v 11 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : ¬ v 68 := u4x0 (d13560 v h) b12 b11 b2
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b9 : ¬ v 9 := u4x0 h.g0.c24 (neg2 b13) (neg2 b10) (neg2 b14)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b5 : ¬ v 5 := u6x0 (d13967 v h) b230 (neg2 b41) (neg2 b14) (neg2 b13) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : ¬ v 6 := u8x4 (d13483 v h) b9 b3 b4 b5 (neg2 b10) b11 (neg2 b1)
  exact u4x4 (d11618 v h) b6 (neg2 b71) (neg2 b70) b105

theorem d13969 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 194 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x0 (d13961 v h) b3 (neg2 b61) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b68 : ¬ v 68 := u4x0 (d13560 v h) b12 b11 b2
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b14 : v 14 := u6x0 (d13963 v h) b12 b194 b3 (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x0 h.g0.c24 (neg2 b13) (neg2 b10) (neg2 b14)
  have b63 : ¬ v 63 := u4x3 h.g4.c360 (neg2 b10) (neg2 b14) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b41 : v 41 := u6x0 (d13964 v h) (neg2 b14) b12 b3 (neg2 b61) (neg2 b1)
  have b46 : v 46 := u6x0 (d13966 v h) b273 b12 b194 b11 b2
  have b4 : v 4 := u7x0 (d13968 v h) (neg2 b41) (neg2 b14) b12 b11 b3 (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  have b57 : v 57 := u9x0 (d13965 v h) (neg2 b4) b9 (neg2 b10) b327 b306 b3 (neg2 b61) (neg2 b1)
  have b62 : v 62 := u5x2 h.g20.c2842 b58 b69 b63 b72
  exact u4x4 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57) (neg2 b62)

theorem d13970 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 63 ∨ ¬ v 4 ∨ ¬ v 12 ∨ v 69 ∨ ¬ v 61 ∨ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u4x3 h.g4.c359 (neg2 b10) (neg2 b12) (neg2 b61)
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  exact u5x5 h.g20.c2842 b58 b69 b62 b63 b72

theorem d13971 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 4 ∨ ¬ v 12 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x0 (d13961 v h) b3 (neg2 b61) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b10 : ¬ v 10 := u7x0 (d13970 v h) b63 (neg2 b4) (neg2 b12) b69 (neg2 b61) b72
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b68 : v 68 := u5x4 h.g10.c1087 b3 b10 b66 (neg2 b71)
  exact u7x7 (d13588 v h) b9 b206 b242 b172 b241 b205 (neg2 b68)

theorem d13972 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 14 ∨ ¬ v 41 ∨ v 194 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x0 (d13961 v h) b3 (neg2 b61) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b16 : v 16 := u5x4 h.g10.c1098 b3 b10 (neg2 b70) (neg2 b71)
  have b68 : v 68 := u5x4 h.g10.c1087 b3 b10 b66 (neg2 b71)
  have b9 : v 9 := u7x0 (d13588 v h) b206 b242 b172 b241 b205 (neg2 b68)
  have b15 : ¬ v 15 := u4x1 h.g0.c28 (neg2 b13) (neg2 b14) (neg2 b16)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b230 : v 230 := u5x4 h.g40.c5197 b10 b122 b45 b194
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b360 : ¬ v 360 := u3x0 h.g53.c7251 (neg2 b230) b2
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b5 : v 5 := u3x2 h.g53.c7244 (neg2 b359) (neg2 b199)
  have b59 : ¬ v 59 := u4x2 h.g2.c183 (neg2 b5) (neg2 b9) (neg2 b61)
  have b6 : ¬ v 6 := u4x2 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b14)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  exact u5x5 h.g37.c4714 b6 b122 b43 (neg2 b199) b59

theorem d13973 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 41 ∨ v 194 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b12 : v 12 := u5x0 (d13969 v h) b194 b3 (neg2 b61) (neg2 b1)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x0 (d13961 v h) b3 (neg2 b61) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b10 : v 10 := u7x0 (d13972 v h) (neg2 b14) (neg2 b41) b194 b3 (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x0 h.g0.c24 (neg2 b13) (neg2 b10) (neg2 b14)
  have b63 : ¬ v 63 := u4x3 h.g4.c360 (neg2 b10) (neg2 b14) (neg2 b61)
  have b4 : ¬ v 4 := u7x2 (d13970 v h) (neg2 b10) b63 (neg2 b12) b69 (neg2 b61) b72
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b5 : ¬ v 5 := u6x0 (d13967 v h) b230 (neg2 b41) (neg2 b14) (neg2 b13) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : ¬ v 6 := u8x4 (d13483 v h) b9 b3 b4 b5 (neg2 b10) b11 (neg2 b1)
  exact u4x4 (d11618 v h) b6 (neg2 b71) (neg2 b70) b105

theorem d13974 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 194 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b12 : v 12 := u5x0 (d13969 v h) b194 b3 (neg2 b61) (neg2 b1)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x0 (d13961 v h) b3 (neg2 b61) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b14 : ¬ v 14 := u6x0 (d13973 v h) (neg2 b41) b194 b3 (neg2 b61) (neg2 b1)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b230 : v 230 := u5x4 h.g43.c5847 b14 b122 b47 b194
  have b63 : v 63 := u5x4 h.g43.c5849 b14 b122 b47 b194
  have b252 : ¬ v 252 := u5x4 h.g43.c5848 b14 b122 b47 b194
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b9 : ¬ v 9 := u4x0 h.g2.c192 (neg2 b13) (neg2 b61) (neg2 b63)
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b335 : v 335 := u5x3 h.g51.c7058 (neg2 b71) b333 b334 b336
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b189 : ¬ v 189 := u3x1 h.g51.c7043 (neg2 b335) b3
  have b4 : v 4 := u6x3 (d10002 v h) (neg2 b230) b11 b305 b273 b2
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b34 : v 34 := u5x1 h.g35.c4430 b2 (neg2 b158) b189 (neg2 b230)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b10 : v 10 := u3x2 h.g51.c7047 (neg2 b335) (neg2 b208)
  have b62 : v 62 := u5x4 h.g41.c5479 b11 b38 b153 b189
  exact u4x4 h.g4.c359 (neg2 b10) (neg2 b12) (neg2 b61) (neg2 b62)

theorem d13975 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b11 : ¬ v 11 := u4x0 (d13961 v h) b3 (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b12 : v 12 := u5x0 (d13969 v h) b194 b3 (neg2 b61) (neg2 b1)
  have b41 : ¬ v 41 := u5x0 (d13974 v h) b194 b3 (neg2 b61) (neg2 b1)
  have b57 : v 57 := u4x2 (d7986 v h) b3 b41 b194
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b4 : ¬ v 4 := u6x1 (d13971 v h) (neg2 b57) (neg2 b12) b3 (neg2 b61) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : v 273 := u6x2 (d10281 v h) b4 b11 b41 b3 b2
  exact u2x2 h.g46.c6529 (neg2 b273) b136

theorem d13976 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 9 ∨ ¬ v 71 ∨ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b68 : v 68 := u5x4 h.g10.c1087 b3 b10 b66 (neg2 b71)
  exact u7x7 (d13588 v h) b9 b206 b242 b172 b241 b205 (neg2 b68)

theorem d13977 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b194 : v 194 := u4x0 (d13975 v h) b3 (neg2 b61) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x0 (d13961 v h) b3 (neg2 b61) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b4 : v 4 := u6x3 (d10001 v h) (neg2 b194) b11 b305 b273 b2
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b10 : v 10 := u5x0 (d13976 v h) b9 (neg2 b71) b3 b2
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  have b34 : v 34 := u5x1 h.g35.c4434 b2 (neg2 b158) (neg2 b194) b58
  have b57 : v 57 := u4x2 (d9143 v h) b58 (neg2 b194) (neg2 b158)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b12 : ¬ v 12 := u6x2 (d13971 v h) (neg2 b57) (neg2 b4) b3 (neg2 b61) (neg2 b1)
  have b306 : v 306 := u7x1 (d13467 v h) (neg2 b244) b37 b3 b9 b11 b2
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  exact u2x2 h.g48.c6802 (neg2 b306) b176

theorem d13978 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 37 ∨ ¬ v 33 ∨ v 230 ∨ ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 4 ∨ ¬ v 58 ∨ v 11 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b40 : ¬ v 40 := u4x3 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b36 : v 36 := u5x0 h.g17.c2085 b37 b38 b39 b40
  have b189 : v 189 := u5x3 h.g41.c5479 b11 b38 b153 b62
  have b7 : ¬ v 7 := u4x1 h.g1.c87 (neg2 b1) (neg2 b33) (neg2 b36)
  have b60 : ¬ v 60 := u4x3 h.g8.c681 (neg2 b34) (neg2 b36) (neg2 b58)
  have b8 : ¬ v 8 := u4x1 h.g3.c261 (neg2 b4) (neg2 b34) (neg2 b36)
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b204 : v 204 := u5x3 (d10750 v h) (neg2 b34) b3 b7 (neg2 b1)
  have b44 : v 44 := u5x2 h.g38.c4958 b8 b122 (neg2 b204) b60
  exact u4x4 h.g7.c619 (neg2 b33) (neg2 b36) (neg2 b41) (neg2 b44)

theorem d13979 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 4 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x0 (d13961 v h) b3 (neg2 b61) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b194 : v 194 := u4x0 (d13975 v h) b3 (neg2 b61) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b9 : v 9 := u4x0 (d13977 v h) b3 (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b68 : v 68 := u5x4 h.g10.c1087 b3 b10 b66 (neg2 b71)
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b16 : v 16 := u5x4 h.g10.c1098 b3 b10 (neg2 b70) (neg2 b71)
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b96 : v 96 := u2x1 h.g32.c4037 (neg2 b243)
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b37 : ¬ v 37 := u4x3 h.g1.c88 (neg2 b1) (neg2 b9) (neg2 b33)
  have b34 : ¬ v 34 := u11x0 (d13978 v h) b37 (neg2 b33) b230 (neg2 b12) (neg2 b16) (neg2 b4) (neg2 b58) b11 b3 (neg2 b1)
  have b53 : ¬ v 53 := u6x0 (d13281 v h) (neg2 b9) b34 (neg2 b58) (neg2 b61) (neg2 b1)
  have b45 : v 45 := u5x2 h.g40.c5204 b10 b122 b53 (neg2 b244)
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  exact u5x5 (d10288 v h) b42 b34 b41 b3 b2

theorem d13980 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 10 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b194 : v 194 := u4x0 (d13975 v h) b3 (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b9 : v 9 := u4x0 (d13977 v h) b3 (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b53 : ¬ v 53 := u6x0 (d13281 v h) (neg2 b9) b34 (neg2 b58) (neg2 b61) (neg2 b1)
  have b230 : ¬ v 230 := u5x4 h.g35.c4433 b2 b34 (neg2 b158) (neg2 b194)
  have b45 : v 45 := u5x2 h.g40.c5203 b10 b122 b53 b230
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  exact u5x5 (d10288 v h) b42 b34 b41 b3 b2

theorem d13981 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b194 : v 194 := u4x0 (d13975 v h) b3 (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b9 : v 9 := u4x0 (d13977 v h) b3 (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x0 (d13961 v h) b3 (neg2 b61) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b134 : ¬ v 134 := u3x0 h.g24.c3335 (neg2 b71) b10
  have b16 : v 16 := u5x4 h.g10.c1098 b3 b10 (neg2 b70) (neg2 b71)
  have b68 : v 68 := u5x4 h.g10.c1087 b3 b10 b66 (neg2 b71)
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b62 : ¬ v 62 := u4x3 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58)
  have b276 : ¬ v 276 := u5x0 (d13979 v h) (neg2 b4) b3 (neg2 b61) (neg2 b1)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b135 : v 135 := u4x3 h.g24.c3349 (neg2 b136) b133 b134
  have b84 : v 84 := u2x1 h.g24.c3341 (neg2 b135)
  have b34 : v 34 := u5x0 (d13980 v h) b10 b3 (neg2 b61) (neg2 b1)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b40 : ¬ v 40 := u4x3 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b33 : v 33 := u5x0 h.g15.c1817 b37 b66 b67 (neg2 b84)
  have b189 : v 189 := u5x3 h.g41.c5479 b11 b38 b153 b62
  have b54 : v 54 := u5x3 h.g41.c5485 b11 b38 b153 b62
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b230 : v 230 := u11x3 (d13978 v h) (neg2 b34) b37 (neg2 b33) (neg2 b12) (neg2 b16) (neg2 b4) (neg2 b58) b11 b3 (neg2 b1)
  have b41 : v 41 := u4x2 (d7989 v h) b3 b57 (neg2 b189)
  have b50 : ¬ v 50 := u4x2 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b54)
  have b36 : v 36 := u5x0 h.g17.c2085 b37 b38 b39 b40
  have b44 : ¬ v 44 := u4x3 h.g7.c619 (neg2 b33) (neg2 b36) (neg2 b41)
  have b49 : v 49 := u4x2 (d9959 v h) b50 (neg2 b230) (neg2 b158)
  have b60 : ¬ v 60 := u4x3 h.g8.c681 (neg2 b34) (neg2 b36) (neg2 b58)
  have b8 : ¬ v 8 := u4x1 h.g3.c261 (neg2 b4) (neg2 b34) (neg2 b36)
  have b52 : v 52 := u5x3 h.g38.c4961 b8 b122 b44 b60
  exact u4x4 h.g7.c647 (neg2 b33) (neg2 b36) (neg2 b49) (neg2 b52)

theorem d13982 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b11 : ¬ v 11 := u4x0 (d13961 v h) b3 (neg2 b61) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b194 : v 194 := u4x0 (d13975 v h) b3 (neg2 b61) (neg2 b1)
  have b9 : v 9 := u4x0 (d13977 v h) b3 (neg2 b61) (neg2 b1)
  have b4 : ¬ v 4 := u4x0 (d13981 v h) b3 (neg2 b61) (neg2 b1)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b335 : ¬ v 335 := u3x0 h.g51.c7044 (neg2 b194) b4
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  have b336 : v 336 := u5x4 h.g51.c7058 (neg2 b71) b333 b334 b335
  have b10 : v 10 := u6x1 (d13535 v h) b4 b3 b155 b11 b2
  have b252 : v 252 := u2x1 h.g51.c7050 (neg2 b336)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  exact u3x3 h.g49.c6824 (neg2 b308) (neg2 b252) b14

theorem d13983 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 45 ∨ v 68 ∨ v 67 ∨ ¬ v 10 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b43 : ¬ v 43 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b45)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b35 : v 35 := u5x1 h.g36.c4687 b5 b43 (neg2 b199) b59
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  exact u5x5 h.g15.c1816 b33 b37 b66 b67 b68

theorem d13984 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 10 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b68 : ¬ v 68 := u4x0 (d13565 v h) b4 b11 b2
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b41 : ¬ v 41 := u4x2 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b47)
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b6 : ¬ v 6 := u7x0 (d13983 v h) (neg2 b45) b68 b67 (neg2 b10) (neg2 b61) (neg2 b1)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  exact u4x4 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43) (neg2 b47)

theorem d13985 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 5 ∨ v 6 ∨ v 67 ∨ v 68 ∨ v 41 ∨ ¬ v 11 ∨ v 57 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b59 : ¬ v 59 := u4x2 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b61)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b69 : v 69 := u5x1 h.g17.c2192 b42 b46 b47 b72
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b76 : v 76 := u5x4 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b14
  have b137 : ¬ v 137 := u3x0 h.g24.c3352 (neg2 b69) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b198 : ¬ v 198 := u9x5 (d13886 v h) (neg2 b76) b173 b209 b137 b245 (neg2 b5) (neg2 b11) (neg2 b75)
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  exact u7x7 (d8699 v h) b68 b67 b66 b41 b17 (neg2 b43) (neg2 b19)

theorem d13986 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 67 ∨ v 68 ∨ v 41 ∨ ¬ v 10 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b6 : ¬ v 6 := u7x0 (d13983 v h) (neg2 b45) b68 b67 (neg2 b10) (neg2 b61) (neg2 b1)
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b11 : v 11 := u5x0 (d13984 v h) (neg2 b10) b4 (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b57 : ¬ v 57 := u4x2 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b61)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b43 : ¬ v 43 := u10x0 (d13985 v h) (neg2 b5) b6 b67 b68 b41 (neg2 b11) b57 (neg2 b61) (neg2 b1)
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b59 : v 59 := u5x4 h.g37.c4714 b6 b122 b43 (neg2 b199)
  have b42 : v 42 := u8x2 (d9093 v h) (neg2 b230) b43 b376 b348 b320 b85 (neg2 b199)
  have b280 : ¬ v 280 := u3x0 h.g46.c6588 (neg2 b230) b4
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b58 : ¬ v 58 := u4x2 h.g8.c738 (neg2 b42) (neg2 b45) (neg2 b61)
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  have b71 : v 71 := u5x3 h.g20.c2836 b58 b69 b62 b72
  have b73 : ¬ v 73 := u8x1 (d13395 v h) (neg2 b3) (neg2 b5) (neg2 b71) b58 (neg2 b61) (neg2 b11) (neg2 b1)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  exact u2x2 h.g22.c3127 (neg2 b105) b73

theorem d13987 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 68 ∨ v 41 ∨ ¬ v 10 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b11 : v 11 := u5x0 (d13984 v h) (neg2 b10) b4 (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b57 : ¬ v 57 := u4x2 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b61)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b6 : ¬ v 6 := u7x0 (d13983 v h) (neg2 b45) b68 b67 (neg2 b10) (neg2 b61) (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b5 : ¬ v 5 := u8x0 (d13986 v h) b67 b68 b41 (neg2 b10) b4 (neg2 b61) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b59 : ¬ v 59 := u4x2 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b61)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b153 : ¬ v 153 := u4x1 (d13273 v h) b59 b57 (neg2 b199)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b37 : ¬ v 37 := u4x1 h.g7.c631 (neg2 b35) (neg2 b43) (neg2 b45)
  have b198 : ¬ v 198 := u3x0 h.g29.c3754 (neg2 b96) b59
  have b33 : v 33 := u5x0 h.g15.c1816 b37 b66 b67 b68
  exact u8x8 (d11627 v h) b198 (neg2 b35) b5 b6 (neg2 b1) b57 b105 (neg2 b33)

theorem d13988 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 106 ∨ ¬ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d13989 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 5 ∨ ¬ v 67 ∨ ¬ v 11 ∨ v 4 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  exact u6x6 (d13648 v h) (neg2 b5) b230 b194 (neg2 b3) (neg2 b11) (neg2 b1)

theorem d13990 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 45 ∨ ¬ v 67 ∨ ¬ v 10 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b11 : v 11 := u5x0 (d13984 v h) (neg2 b10) b4 (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b61)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b42 : v 42 := u7x0 (d13989 v h) (neg2 b5) (neg2 b67) (neg2 b11) b4 (neg2 b3) (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g8.c738 (neg2 b42) (neg2 b45) (neg2 b61)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b230 : v 230 := u6x1 (d13648 v h) (neg2 b5) b194 (neg2 b3) (neg2 b11) (neg2 b1)
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  exact u5x5 h.g31.c3954 (neg2 b230) b226 b227 b228 b229

theorem d13991 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 67 ∨ ¬ v 10 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u7x0 (d13990 v h) (neg2 b45) (neg2 b67) (neg2 b10) b4 (neg2 b61) (neg2 b1)
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b43 : ¬ v 43 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b45)
  have b198 : v 198 := u5x3 (d13177 v h) b5 b196 (neg2 b67) (neg2 b199)
  exact u3x3 h.g29.c3753 (neg2 b198) (neg2 b88) b43

theorem d13992 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 243 ∨ ¬ v 67 ∨ ¬ v 10 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b241 : v 241 := u4x1 h.g32.c4045 (neg2 b244) b242 b243
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  exact u2x2 h.g32.c4021 (neg2 b241) b94

theorem d13993 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 5 ∨ ¬ v 47 ∨ v 57 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  exact u4x4 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43) (neg2 b47)

theorem d13994 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 59 ∨ ¬ v 42 ∨ ¬ v 5 ∨ v 12 ∨ ¬ v 11 ∨ v 57 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b58 : ¬ v 58 := u4x2 h.g8.c736 (neg2 b42) (neg2 b43) (neg2 b59)
  have b194 : v 194 := u5x3 h.g41.c5524 b12 b122 b46 b62
  exact u4x4 (d9143 v h) b58 (neg2 b194) b57 (neg2 b158)

theorem d13995 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 41 ∨ ¬ v 10 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b11 : v 11 := u5x0 (d13984 v h) (neg2 b10) b4 (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b57 : ¬ v 57 := u4x2 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b61)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b67 : v 67 := u7x0 (d13987 v h) b68 b41 (neg2 b10) b4 (neg2 b61) (neg2 b1)
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b45 : ¬ v 45 := u6x0 (d13991 v h) (neg2 b67) (neg2 b10) b4 (neg2 b61) (neg2 b1)
  have b47 : v 47 := u5x3 h.g17.c2147 b41 b45 b66 b68
  have b243 : ¬ v 243 := u3x0 h.g32.c4043 (neg2 b88) b45
  have b5 : v 5 := u6x0 (d13992 v h) b243 (neg2 b67) (neg2 b10) (neg2 b61) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b42 : v 42 := u7x0 (d13989 v h) (neg2 b5) (neg2 b67) (neg2 b11) b4 (neg2 b3) (neg2 b1)
  have b59 : v 59 := u6x0 (d13993 v h) (neg2 b5) (neg2 b47) b57 (neg2 b61) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b43 : ¬ v 43 := u8x0 (d13994 v h) (neg2 b59) (neg2 b42) (neg2 b5) b12 (neg2 b11) b57 b122
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b229 : v 229 := u5x4 h.g31.c3954 (neg2 b230) b226 b227 b228
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b96 : v 96 := u2x1 h.g31.c3946 (neg2 b229)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b58 : v 58 := u3x2 h.g26.c3489 (neg2 b157) (neg2 b96)
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  exact u4x4 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46) (neg2 b47)

theorem d13996 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 5 ∨ v 71 ∨ ¬ v 87 ∨ ¬ v 11 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b58 : v 58 := u6x3 (d13424 v h) (neg2 b105) b72 b71 (neg2 b11) (neg2 b1)
  exact u7x7 (d13259 v h) b43 (neg2 b73) (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b1)

theorem d13997 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 43 ∨ ¬ v 5 ∨ ¬ v 87 ∨ ¬ v 11 ∨ v 57 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b45 : ¬ v 45 := u4x1 h.g8.c743 (neg2 b43) (neg2 b59) (neg2 b61)
  have b42 : ¬ v 42 := u8x2 (d13994 v h) (neg2 b43) (neg2 b59) (neg2 b5) b12 (neg2 b11) b57 b122
  exact u5x5 h.g18.c2243 b42 b45 b46 (neg2 b87) b72

theorem d13998 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 41 ∨ ¬ v 10 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b68 : v 68 := u6x0 (d13995 v h) b41 (neg2 b10) b4 (neg2 b61) (neg2 b1)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b11 : v 11 := u5x0 (d13984 v h) (neg2 b10) b4 (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b57 : ¬ v 57 := u4x2 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b61)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b43 : v 43 := u7x0 (d13996 v h) (neg2 b5) b71 (neg2 b87) (neg2 b11) (neg2 b61) (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b59 : ¬ v 59 := u8x0 (d13997 v h) (neg2 b43) (neg2 b5) (neg2 b87) (neg2 b11) b57 (neg2 b61) (neg2 b1)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b280 : ¬ v 280 := u2x0 h.g46.c6586 b244
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b17 : ¬ v 17 := u9x2 (d13877 v h) b71 b57 b41 b21 (neg2 b18) b69 (neg2 b11) (neg2 b1)
  exact u8x8 (d13315 v h) (neg2 b42) b17 b155 b41 (neg2 b18) (neg2 b58) (neg2 b61) b2

theorem d13999 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 5 ∨ ¬ v 156 ∨ ¬ v 68 ∨ v 57 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  exact u9x9 (d13780 v h) (neg2 b68) b5 b163 (neg2 b58) b59 b231 (neg2 b156) (neg2 b61) (neg2 b1)

theorem d14000 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 10 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b61)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b68 : v 68 := u6x0 (d13995 v h) b41 (neg2 b10) b4 (neg2 b61) (neg2 b1)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b5 : ¬ v 5 := u6x0 (d13998 v h) b41 (neg2 b10) b4 (neg2 b61) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b59 : v 59 := u7x0 (d13999 v h) b5 (neg2 b156) (neg2 b68) b57 (neg2 b61) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 h.g4.c351 (neg2 b10) (neg2 b59) (neg2 b61)
  have b19 : ¬ v 19 := u6x0 (d13763 v h) b5 (neg2 b59) b57 (neg2 b18) b2
  exact u7x7 (d11410 v h) b6 (neg2 b70) b198 b19 b195 (neg2 b199) b105

theorem d14001 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 41 ∨ ¬ v 11 ∨ v 57 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b194 : v 194 := u5x3 h.g41.c5522 b12 b122 b46 b230
  have b54 : v 54 := u5x3 h.g41.c5528 b12 b122 b46 b230
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b55 : ¬ v 55 := u4x3 h.g2.c166 (neg2 b11) (neg2 b13) (neg2 b54)
  exact u5x5 (d8706 v h) b2 b47 (neg2 b276) b14 b55

theorem d14002 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b61)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b11 : v 11 := u5x0 (d13984 v h) (neg2 b10) b4 (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b41 : v 41 := u5x0 (d14000 v h) (neg2 b10) b4 (neg2 b61) (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b276 : ¬ v 276 := u6x0 (d14001 v h) (neg2 b41) (neg2 b11) b57 (neg2 b61) (neg2 b1)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b5 : v 5 := u3x2 h.g46.c6548 (neg2 b275) (neg2 b199)
  have b62 : v 62 := u5x4 h.g41.c5524 b12 b122 b46 b194
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b59 : ¬ v 59 := u4x2 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b62)
  exact u5x5 h.g37.c4714 b6 b122 b43 (neg2 b199) b59

theorem d14003 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 276 ∨ ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b9 : ¬ v 9 := u4x0 h.g2.c191 (neg2 b11) (neg2 b61) (neg2 b62)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b5 : v 5 := u3x2 h.g46.c6548 (neg2 b275) (neg2 b199)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b59 : ¬ v 59 := u4x2 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b62)
  exact u5x5 h.g37.c4714 b6 b122 b43 (neg2 b199) b59

theorem d14004 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 41 ∨ v 57 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b276 : ¬ v 276 := u6x0 (d14001 v h) (neg2 b41) (neg2 b11) b57 (neg2 b61) (neg2 b1)
  have b62 : ¬ v 62 := u6x0 (d14003 v h) b276 (neg2 b11) (neg2 b41) (neg2 b61) (neg2 b1)
  have b194 : v 194 := u5x3 h.g41.c5524 b12 b122 b46 b62
  have b54 : v 54 := u5x3 h.g41.c5530 b12 b122 b46 b62
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b55 : ¬ v 55 := u4x3 h.g2.c166 (neg2 b11) (neg2 b13) (neg2 b54)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b63 : v 63 := u5x4 h.g43.c5855 b14 b122 b47 b55
  exact u4x4 h.g2.c192 (neg2 b9) (neg2 b13) (neg2 b61) (neg2 b63)

theorem d14005 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 211 ∨ v 247 ∨ ¬ v 71 ∨ v 140 ∨ v 209 ∨ v 245 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b140 : ¬ v 140 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d14006 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 336 ∨ ¬ v 71 ∨ v 11 ∨ v 10 ∨ v 4 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b273 : v 273 := u6x4 (d10001 v h) (neg2 b194) b11 b305 b4 b2
  have b335 : ¬ v 335 := u3x0 h.g51.c7044 (neg2 b194) b4
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b333 : v 333 := u5x1 h.g51.c7058 (neg2 b71) b334 b335 b336
  exact u3x3 h.g51.c7031 (neg2 b333) (neg2 b136) b10

theorem d14007 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 57 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : ¬ v 11 := u5x0 (d14004 v h) (neg2 b41) b57 (neg2 b61) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b251 : ¬ v 251 := u3x0 h.g33.c4093 (neg2 b88) b47
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  have b194 : ¬ v 194 := u7x0 (d14006 v h) b336 (neg2 b71) b11 b10 b4 b2
  have b230 : v 230 := u5x4 h.g43.c5847 b14 b122 b47 b194
  have b63 : v 63 := u5x4 h.g43.c5849 b14 b122 b47 b194
  have b273 : v 273 := u6x4 (d10002 v h) (neg2 b230) b11 b305 b4 b2
  have b9 : ¬ v 9 := u4x0 h.g2.c192 (neg2 b13) (neg2 b61) (neg2 b63)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  exact u2x2 (d8050 v h) (neg2 b136) b9

theorem d14008 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 194 ∨ ¬ v 45 ∨ v 14 ∨ ¬ v 13 ∨ ¬ v 61 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : ¬ v 63 := u4x3 h.g2.c192 (neg2 b9) (neg2 b13) (neg2 b61)
  have b47 : ¬ v 47 := u4x3 h.g1.c136 (neg2 b9) (neg2 b13) (neg2 b45)
  exact u5x5 h.g43.c5849 b14 b122 b47 b194 b63

theorem d14009 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 273 ∨ v 14 ∨ v 11 ∨ v 10 ∨ v 306 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b216 : v 216 := u2x1 h.g51.c7042 (neg2 b335)
  have b208 : ¬ v 208 := u3x1 h.g51.c7047 (neg2 b335) b10
  have b307 : ¬ v 307 := u3x0 h.g48.c6816 (neg2 b216) b14
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b276 : ¬ v 276 := u5x1 (d10312 v h) b11 b307 b306 (neg2 b70)
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d14010 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 47 ∨ v 230 ∨ ¬ v 13 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b43 : ¬ v 43 := u4x2 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b47)
  exact u5x5 h.g37.c4712 b6 b122 b43 (neg2 b199) b230

theorem d14011 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 11 ∨ v 57 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b41 : ¬ v 41 := u5x0 (d14007 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b68 : ¬ v 68 := u4x0 (d13565 v h) b4 b11 b2
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b9 : ¬ v 9 := u7x0 (d14008 v h) b194 (neg2 b45) b14 (neg2 b13) (neg2 b61) b122
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b63 : ¬ v 63 := u4x3 h.g8.c752 (neg2 b45) (neg2 b47) (neg2 b61)
  have b335 : ¬ v 335 := u7x0 (d14009 v h) b273 b14 b11 b10 b306 b2
  have b5 : ¬ v 5 := u6x0 (d14010 v h) (neg2 b47) b230 (neg2 b13) (neg2 b3) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b59 : ¬ v 59 := u9x2 (d13404 v h) b67 b41 (neg2 b3) (neg2 b6) b5 b68 (neg2 b61) (neg2 b1)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b153 : ¬ v 153 := u4x1 (d13273 v h) b59 b57 (neg2 b199)
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b96 : v 96 := u2x1 h.g32.c4037 (neg2 b243)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b143 : ¬ v 143 := u3x0 h.g25.c3398 (neg2 b96) b63
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b336 : ¬ v 336 := u3x0 h.g51.c7055 (neg2 b244) b10
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b333 : v 333 := u5x1 h.g51.c7058 (neg2 b71) b334 b335 b336
  have b144 : ¬ v 144 := u4x0 h.g25.c3399 b141 b142 b143
  exact u2x2 h.g51.c7026 (neg2 b333) b144

theorem d14012 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 57 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : ¬ v 41 := u5x0 (d14007 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b68 : ¬ v 68 := u4x0 (d13565 v h) b4 b11 b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b194 : v 194 := u6x0 (d14011 v h) b11 b57 b4 (neg2 b61) (neg2 b1)
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b193 : v 193 := u5x4 h.g28.c3722 (neg2 b194) b190 b191 b192
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  exact u3x3 h.g28.c3720 (neg2 b193) (neg2 b88) b42

theorem d14013 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 58 ∨ ¬ v 194 ∨ v 10 ∨ v 4 ∨ ¬ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b134 : ¬ v 134 := u3x0 h.g24.c3335 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b193 : v 193 := u5x4 h.g28.c3722 (neg2 b194) b190 b191 b192
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b92 : v 92 := u2x1 h.g28.c3714 (neg2 b193)
  have b42 : v 42 := u3x2 h.g28.c3720 (neg2 b193) (neg2 b88)
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b135 : ¬ v 135 := u3x0 h.g24.c3346 (neg2 b88) b45
  have b207 : ¬ v 207 := u3x0 h.g29.c3811 (neg2 b88) b45
  have b244 : ¬ v 244 := u5x4 h.g40.c5204 b10 b122 b45 b53
  have b136 : ¬ v 136 := u4x0 h.g24.c3349 b133 b134 b135
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d14014 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 45 ∨ ¬ v 194 ∨ v 57 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b71 : ¬ v 71 := u7x0 (d14013 v h) (neg2 b58) (neg2 b194) b10 b4 (neg2 b61) b2
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b11 : v 11 := u5x0 (d14012 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b41 : ¬ v 41 := u5x0 (d14007 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b47 : v 47 := u5x3 h.g17.c2148 b41 b45 b66 (neg2 b88)
  have b67 : v 67 := u5x3 h.g17.c2142 b41 b45 b66 (neg2 b88)
  have b46 : ¬ v 46 := u4x2 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b47)
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b42 : v 42 := u5x0 h.g17.c2240 b45 b46 b71 b72
  have b193 : v 193 := u5x4 h.g28.c3722 (neg2 b194) b190 b191 b192
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b92 : v 92 := u2x1 h.g28.c3714 (neg2 b193)
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b55 : ¬ v 55 := u4x3 h.g8.c712 (neg2 b42) (neg2 b47) (neg2 b50)
  have b230 : v 230 := u5x4 h.g40.c5203 b10 b122 b45 b53
  have b49 : v 49 := u5x0 h.g19.c2472 b53 b66 b55 b68
  have b34 : v 34 := u5x1 h.g35.c4433 b2 (neg2 b158) (neg2 b194) (neg2 b230)
  have b33 : ¬ v 33 := u4x0 h.g7.c645 (neg2 b34) (neg2 b49) (neg2 b50)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b39 : ¬ v 39 := u4x1 h.g7.c628 (neg2 b34) (neg2 b42) (neg2 b47)
  exact u5x5 h.g15.c1822 b33 b37 b66 b39 b68

theorem d14015 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 194 ∨ v 57 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b41 : ¬ v 41 := u5x0 (d14007 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b88 : ¬ v 88 := u7x0 (d14014 v h) b45 (neg2 b194) b57 b4 (neg2 b61) (neg2 b1)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b68 : v 68 := u5x4 h.g17.c2144 b41 b45 b66 (neg2 b87)
  have b48 : v 48 := u5x4 h.g17.c2146 b41 b45 b66 (neg2 b87)
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b192 : v 192 := u5x3 h.g28.c3722 (neg2 b194) b190 b191 b193
  have b91 : v 91 := u2x1 h.g28.c3706 (neg2 b192)
  have b42 : v 42 := u3x2 h.g28.c3712 (neg2 b192) (neg2 b87)
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b17 : v 17 := u8x1 (d13315 v h) (neg2 b42) b155 b41 (neg2 b18) (neg2 b58) (neg2 b61) b2
  exact u9x9 (d13253 v h) (neg2 b50) (neg2 b48) (neg2 b42) b67 (neg2 b18) (neg2 b17) (neg2 b58) (neg2 b61) b66

theorem d14016 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 42 ∨ ¬ v 58 ∨ ¬ v 194 ∨ v 41 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b349 : ¬ v 349 := u3x0 h.g52.c7160 (neg2 b194) b42
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b350 : v 350 := u4x3 h.g53.c7174 (neg2 b87) b348 b349
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b193 : v 193 := u5x4 h.g28.c3722 (neg2 b194) b190 b191 b192
  have b225 : ¬ v 225 := u3x1 h.g52.c7167 (neg2 b350) b41
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b68 : ¬ v 68 := u3x1 h.g28.c3715 (neg2 b193) b2
  have b34 : v 34 := u5x1 h.g35.c4432 b2 (neg2 b158) (neg2 b194) b225
  have b17 : v 17 := u5x0 h.g12.c1331 b21 b66 (neg2 b75) b68
  exact u8x8 (d13575 v h) (neg2 b34) (neg2 b18) (neg2 b61) b68 b67 (neg2 b17) (neg2 b58) b66

theorem d14017 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 57 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : ¬ v 41 := u5x0 (d14007 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b45 : v 45 := u6x0 (d14015 v h) (neg2 b194) b57 b4 (neg2 b61) (neg2 b1)
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b377 : ¬ v 377 := u3x0 h.g55.c7392 (neg2 b194) b42
  have b88 : v 88 := u8x0 (d14016 v h) b42 (neg2 b58) (neg2 b194) b41 b4 (neg2 b61) (neg2 b1)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b378 : v 378 := u4x3 h.g55.c7406 (neg2 b88) b376 b377
  have b192 : v 192 := u5x3 h.g28.c3722 (neg2 b194) b190 b191 b193
  have b225 : ¬ v 225 := u3x1 h.g55.c7399 (neg2 b378) b41
  have b18 : v 18 := u3x2 h.g28.c3709 (neg2 b192) (neg2 b75)
  have b67 : ¬ v 67 := u3x1 h.g28.c3707 (neg2 b192) b2
  have b87 : ¬ v 87 := u3x1 h.g28.c3712 (neg2 b192) b42
  have b34 : v 34 := u5x1 h.g35.c4432 b2 (neg2 b158) (neg2 b194) b225
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b17 : ¬ v 17 := u8x5 (d13575 v h) (neg2 b34) (neg2 b18) (neg2 b61) b68 b67 (neg2 b58) b66
  exact u5x5 h.g12.c1331 b17 b21 b66 (neg2 b75) b68

theorem d14019 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 67 ∨ ¬ v 58 ∨ ¬ v 157 ∨ v 68 ∨ v 10 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b76 : ¬ v 76 := u8x1 (d12992 v h) b10 b206 b170 b242 b134 b21 (neg2 b70)
  have b17 : v 17 := u5x0 h.g12.c1331 b21 b66 (neg2 b75) b68
  have b6 : v 6 := u5x0 h.g11.c1180 b10 (neg2 b70) b14 b76
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b50 : ¬ v 50 := u8x0 (d13781 v h) (neg2 b17) b68 (neg2 b58) (neg2 b18) b67 (neg2 b61) b66
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b92 : ¬ v 92 := u3x1 h.g26.c3488 (neg2 b157) b50
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d14020 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 14 ∨ ¬ v 13 ∨ v 194 ∨ v 12 ∨ ¬ v 11 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46) (neg2 b47)

theorem d14021 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 156 ∨ ¬ v 88 ∨ ¬ v 45 ∨ v 57 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b194 : ¬ v 194 := u5x0 (d14017 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b11 : v 11 := u5x0 (d14012 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b230 : v 230 := u7x0 (d14020 v h) b14 (neg2 b13) b194 b12 (neg2 b11) b122
  have b228 : v 228 := u5x3 h.g31.c3954 (neg2 b230) b226 b227 b229
  have b18 : v 18 := u3x2 h.g31.c3941 (neg2 b228) (neg2 b75)
  have b67 : ¬ v 67 := u3x1 h.g31.c3939 (neg2 b228) b2
  exact u8x8 (d14019 v h) (neg2 b18) b67 (neg2 b58) (neg2 b157) b68 b10 (neg2 b61) (neg2 b1)

theorem d14022 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 279 ∨ v 14 ∨ v 229 ∨ v 43 ∨ v 68 ∨ ¬ v 45 ∨ v 57 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b194 : ¬ v 194 := u5x0 (d14017 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b11 : v 11 := u5x0 (d14012 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b41 : ¬ v 41 := u5x0 (d14007 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b9 : ¬ v 9 := u7x0 (d14008 v h) b194 (neg2 b45) b14 (neg2 b13) (neg2 b61) b122
  have b230 : v 230 := u7x0 (d14020 v h) b14 (neg2 b13) b194 b12 (neg2 b11) b122
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b280 : ¬ v 280 := u3x0 h.g46.c6588 (neg2 b230) b4
  have b228 : v 228 := u5x3 h.g31.c3954 (neg2 b230) b226 b227 b229
  have b42 : v 42 := u8x2 (d9093 v h) (neg2 b230) b43 b376 b348 b320 b85 (neg2 b199)
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  have b18 : v 18 := u3x2 h.g31.c3941 (neg2 b228) (neg2 b75)
  have b71 : ¬ v 71 := u3x1 h.g31.c3940 (neg2 b228) b4
  have b21 : ¬ v 21 := u4x1 h.g5.c430 (neg2 b18) (neg2 b42) (neg2 b45)
  have b17 : ¬ v 17 := u9x2 (d13877 v h) b71 b57 b41 b21 (neg2 b18) b69 (neg2 b11) (neg2 b1)
  exact u5x5 h.g12.c1331 b17 b21 b66 (neg2 b75) b68

theorem d14023 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 170 ∨ ¬ v 216 ∨ v 353 ∨ v 340 ∨ v 229 ∨ ¬ v 59 ∨ v 68 ∨ ¬ v 45 ∨ v 57 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inl z))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b353 : ¬ v 353 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b43 : ¬ v 43 := u4x0 h.g8.c743 (neg2 b45) (neg2 b59) (neg2 b61)
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b279 : ¬ v 279 := u3x0 h.g46.c6584 (neg2 b216) b14
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b13 : ¬ v 13 := u11x0 (d14022 v h) b279 b14 b229 b43 b68 (neg2 b45) b57 b4 (neg2 b61) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b19 : v 19 := u3x2 h.g51.c7078 (neg2 b339) (neg2 b199)
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b76 : ¬ v 76 := u8x1 (d12992 v h) b10 b206 b170 b242 b134 b21 (neg2 b70)
  have b17 : v 17 := u5x0 h.g12.c1331 b21 b66 (neg2 b75) b68
  have b6 : v 6 := u5x0 h.g11.c1180 b10 (neg2 b70) b14 b76
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17) (neg2 b19)

theorem d14024 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 45 ∨ v 194 ∨ v 12 ∨ ¬ v 11 ∨ ¬ v 61 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b61)
  have b46 : ¬ v 46 := u4x3 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45)
  exact u5x5 h.g41.c5524 b12 b122 b46 b194 b62

theorem d14025 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ ¬ v 88 ∨ ¬ v 45 ∨ v 57 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b11 : v 11 := u5x0 (d14012 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b194 : ¬ v 194 := u5x0 (d14017 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u7x0 (d14024 v h) (neg2 b45) b194 b12 (neg2 b11) (neg2 b61) b122
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b41 : ¬ v 41 := u5x0 (d14007 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b58 : ¬ v 58 := u8x0 (d14021 v h) b156 (neg2 b88) (neg2 b45) b57 b4 (neg2 b61) (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b43 : ¬ v 43 := u4x0 h.g8.c743 (neg2 b45) (neg2 b59) (neg2 b61)
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b350 : ¬ v 350 := u2x0 h.g52.c7166 b252
  have b353 : ¬ v 353 := u2x0 h.g53.c7191 b252
  have b216 : v 216 := u2x1 h.g53.c7216 (neg2 b356)
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b14 : v 14 := u13x0 (d14023 v h) b170 (neg2 b216) b353 b340 b229 (neg2 b59) b68 (neg2 b45) b57 b4 (neg2 b61) (neg2 b1)
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  have b275 : ¬ v 275 := u3x0 h.g46.c6551 (neg2 b216) b13
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b5 : ¬ v 5 := u6x0 (d13648 v h) b230 b194 (neg2 b3) (neg2 b11) (neg2 b1)
  have b6 : v 6 := u5x0 h.g37.c4712 b122 b43 (neg2 b199) b230
  have b67 : ¬ v 67 := u3x1 h.g32.c4030 (neg2 b242) b9
  exact u9x9 (d13404 v h) b67 b41 (neg2 b59) (neg2 b3) (neg2 b6) b5 b68 (neg2 b61) (neg2 b1)

theorem d14026 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 156 ∨ ¬ v 88 ∨ ¬ v 45 ∨ v 376 ∨ v 57 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b43 : ¬ v 43 := u4x0 h.g8.c743 (neg2 b45) (neg2 b59) (neg2 b61)
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b378 : v 378 := u4x3 h.g55.c7406 (neg2 b88) b376 b377
  exact u2x2 h.g55.c7398 (neg2 b378) b256

theorem d14027 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 45 ∨ v 57 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b194 : ¬ v 194 := u5x0 (d14017 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b11 : v 11 := u5x0 (d14012 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b41 : ¬ v 41 := u5x0 (d14007 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b156 : v 156 := u7x0 (d14025 v h) (neg2 b88) (neg2 b45) b57 b4 (neg2 b61) (neg2 b1)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b58 : v 58 := u8x0 (d14026 v h) (neg2 b156) (neg2 b88) (neg2 b45) b376 b57 (neg2 b61) (neg2 b1)
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b230 : v 230 := u7x0 (d14020 v h) b14 (neg2 b13) b194 b12 (neg2 b11) b122
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  exact u5x5 h.g31.c3954 (neg2 b230) b226 b227 b228 b229

theorem d14028 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 71 ∨ ¬ v 87 ∨ v 273 ∨ v 194 ∨ ¬ v 11 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b230 : v 230 := u7x0 (d14020 v h) b14 (neg2 b13) b194 b12 (neg2 b11) b122
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b5 : v 5 := u3x2 h.g46.c6548 (neg2 b275) (neg2 b199)
  have b43 : v 43 := u7x0 (d13996 v h) (neg2 b5) b71 (neg2 b87) (neg2 b11) (neg2 b61) (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b62 : v 62 := u5x4 h.g41.c5524 b12 b122 b46 b194
  have b63 : v 63 := u5x4 h.g43.c5849 b14 b122 b47 b194
  exact u4x4 h.g2.c194 (neg2 b11) (neg2 b13) (neg2 b62) (neg2 b63)

theorem d14029 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 57 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b194 : ¬ v 194 := u5x0 (d14017 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b11 : v 11 := u5x0 (d14012 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b41 : ¬ v 41 := u5x0 (d14007 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b9 : ¬ v 9 := u7x0 (d14024 v h) (neg2 b45) b194 b12 (neg2 b11) (neg2 b61) b122
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b88 : ¬ v 88 := u6x0 (d14027 v h) (neg2 b45) b57 b4 (neg2 b61) (neg2 b1)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b13 : ¬ v 13 := u8x0 (d14028 v h) b71 (neg2 b87) b273 b194 (neg2 b11) (neg2 b61) (neg2 b1)
  have b58 : ¬ v 58 := u4x1 (d13925 v h) b13 (neg2 b61) (neg2 b1)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b43 : ¬ v 43 := u4x0 h.g8.c743 (neg2 b45) (neg2 b59) (neg2 b61)
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b5 : ¬ v 5 := u7x1 (d13996 v h) b43 b71 (neg2 b87) (neg2 b11) (neg2 b61) (neg2 b1)
  have b350 : v 350 := u4x3 h.g53.c7174 (neg2 b87) b348 b349
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b252 : v 252 := u2x1 h.g52.c7166 (neg2 b350)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  exact u3x3 h.g46.c6559 (neg2 b276) (neg2 b252) b13

theorem d14030 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 58 ∨ ¬ v 230 ∨ v 45 ∨ v 41 ∨ v 227 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b68 : v 68 := u5x4 h.g17.c2144 b41 b45 b66 (neg2 b87)
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  exact u5x5 h.g31.c3954 (neg2 b230) b226 b227 b228 b229

theorem d14031 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 230 ∨ v 45 ∨ v 41 ∨ v 4 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u7x0 (d14030 v h) b58 (neg2 b230) b45 b41 b227 b2
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b67 : v 67 := u5x3 h.g17.c2141 b41 b45 b66 b68
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  exact u5x5 h.g31.c3954 (neg2 b230) b226 b227 b228 b229

theorem d14032 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ ¬ v 13 ∨ v 244 ∨ v 45 ∨ v 194 ∨ v 12 ∨ ¬ v 11 ∨ v 41 ∨ v 172 ∨ v 205 ∨ v 155 ∨ ¬ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b67 : v 67 := u5x3 h.g17.c2141 b41 b45 b66 b68
  have b47 : v 47 := u5x3 h.g17.c2147 b41 b45 b66 b68
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b46 : ¬ v 46 := u4x2 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b47)
  have b207 : ¬ v 207 := u3x0 h.g29.c3811 (neg2 b88) b45
  have b62 : v 62 := u5x4 h.g41.c5524 b12 b122 b46 b194
  have b9 : ¬ v 9 := u4x0 h.g2.c191 (neg2 b11) (neg2 b61) (neg2 b62)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b208 : v 208 := u4x2 h.g39.c5097 b136 b172 b244
  exact u4x4 h.g29.c3813 (neg2 b208) b205 b206 b207

theorem d14033 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b41 : ¬ v 41 := u5x0 (d14007 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b11 : v 11 := u5x0 (d14012 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b194 : ¬ v 194 := u5x0 (d14017 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b45 : ¬ v 45 := u5x0 (d14029 v h) b57 b4 (neg2 b61) (neg2 b1)
  have b244 : ¬ v 244 := u5x4 h.g40.c5198 b10 b122 b45 b194
  have b230 : v 230 := u5x4 h.g40.c5197 b10 b122 b45 b194
  have b58 : v 58 := u6x0 (d14031 v h) (neg2 b230) b45 b41 b4 b2
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b156 : v 156 := u13x0 (d14032 v h) (neg2 b13) b244 b45 b194 b12 (neg2 b11) b41 b172 b205 b155 (neg2 b61) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b68 : v 68 := u5x4 h.g17.c2144 b41 b45 b66 (neg2 b87)
  have b206 : ¬ v 206 := u3x0 h.g29.c3803 (neg2 b87) b45
  have b242 : ¬ v 242 := u3x0 h.g32.c4035 (neg2 b87) b45
  have b9 : v 9 := u7x0 (d13588 v h) b206 b242 b172 b241 b205 (neg2 b68)
  have b62 : ¬ v 62 := u4x3 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b61)
  have b63 : ¬ v 63 := u4x3 h.g2.c192 (neg2 b9) (neg2 b13) (neg2 b61)
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b47 : v 47 := u5x2 h.g43.c5849 b14 b122 b194 b63
  exact u4x4 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46) (neg2 b47)

theorem d14034 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 348 ∨ ¬ v 244 ∨ v 67 ∨ ¬ v 87 ∨ v 63 ∨ v 14 ∨ ¬ v 13 ∨ v 9 ∨ v 172 ∨ v 241 ∨ v 205 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b206 : ¬ v 206 := u3x0 h.g29.c3803 (neg2 b87) b45
  have b242 : ¬ v 242 := u3x0 h.g32.c4035 (neg2 b87) b45
  have b350 : ¬ v 350 := u3x0 h.g52.c7171 (neg2 b244) b45
  have b68 : ¬ v 68 := u7x6 (d13588 v h) b9 b206 b242 b172 b241 b205
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b41 : v 41 := u5x0 h.g17.c2141 b45 b66 b67 b68
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  exact u5x5 h.g43.c5852 b14 b122 b47 (neg2 b216) b63

theorem d14035 (v : Nat → Prop) (h : Inputs v) : v 216 ∨ ¬ v 156 ∨ ¬ v 13 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b216 : ¬ v 216 := fun z => rejected (Or.inl z)
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b57 : v 57 := u4x0 (d14033 v h) b4 (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b194 : v 194 := u8x4 (d14028 v h) (neg2 b13) b71 (neg2 b87) b273 (neg2 b11) (neg2 b61) (neg2 b1)
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b305 : v 305 := u5x2 (d9995 v h) b4 (neg2 b194) b308 b2
  have b144 : ¬ v 144 := u3x1 h.g48.c6800 (neg2 b305) b14
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b279 : ¬ v 279 := u3x0 h.g46.c6580 (neg2 b194) b4
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  have b280 : ¬ v 280 := u3x0 h.g46.c6592 (neg2 b252) b14
  have b21 : v 21 := u3x2 h.g51.c7088 (neg2 b340) (neg2 b244)
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  have b58 : ¬ v 58 := u4x2 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b61)
  exact u5x5 h.g20.c2842 b58 b69 b62 b63 b72

theorem d14036 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 13 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : v 57 := u4x0 (d14033 v h) b4 (neg2 b61) (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b299 : ¬ v 299 := u2x0 h.g48.c6744 b172
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b194 : v 194 := u8x4 (d14028 v h) (neg2 b13) b71 (neg2 b87) b273 (neg2 b11) (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b305 : v 305 := u5x2 (d9995 v h) b4 (neg2 b194) b308 b2
  have b140 : v 140 := u2x1 h.g48.c6794 (neg2 b305)
  have b144 : ¬ v 144 := u3x1 h.g48.c6800 (neg2 b305) b14
  have b382 : ¬ v 382 := u3x0 h.g56.c7438 (neg2 b140) b62
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b45 : v 45 := u13x0 (d14034 v h) b348 (neg2 b244) b67 (neg2 b87) b63 b14 (neg2 b13) b9 b172 b241 b205 (neg2 b1)
  have b41 : ¬ v 41 := u4x0 h.g8.c732 (neg2 b45) (neg2 b57) (neg2 b61)
  have b216 : v 216 := u6x0 (d14035 v h) (neg2 b156) (neg2 b13) b4 (neg2 b61) (neg2 b1)
  have b384 : ¬ v 384 := u3x0 h.g56.c7455 (neg2 b216) b63
  have b300 : ¬ v 300 := u3x0 h.g48.c6758 (neg2 b216) b63
  have b47 : v 47 := u5x2 h.g43.c5852 b14 b122 (neg2 b216) b63
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b46 : ¬ v 46 := u4x2 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b47)
  have b5 : ¬ v 5 := u6x0 (d14010 v h) (neg2 b47) b230 (neg2 b13) (neg2 b3) (neg2 b1)
  have b54 : v 54 := u5x3 h.g41.c5528 b12 b122 b46 b230
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b17 : v 17 := u4x0 (d8017 v h) b235 b41 b49
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b96 : v 96 := u5x2 (d13143 v h) b58 b93 (neg2 b156) b101
  exact u4x4 h.g56.c7456 (neg2 b96) b382 b383 b384

theorem d14037 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 244 ∨ ¬ v 47 ∨ ¬ v 13 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b41 : ¬ v 41 := u4x2 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b47)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b57 : v 57 := u4x0 (d14033 v h) b4 (neg2 b61) (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6816 (neg2 b216) b14
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b140 : v 140 := u2x1 h.g48.c6794 (neg2 b305)
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b46 : ¬ v 46 := u4x2 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b47)
  have b194 : v 194 := u5x3 h.g41.c5524 b12 b122 b46 b62
  have b54 : v 54 := u5x3 h.g41.c5530 b12 b122 b46 b62
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b213 : ¬ v 213 := u2x0 h.g30.c3839 b89
  have b5 : ¬ v 5 := u6x0 (d14010 v h) (neg2 b47) b230 (neg2 b13) (neg2 b3) (neg2 b1)
  have b215 : v 215 := u4x3 h.g30.c3863 (neg2 b216) b213 b214
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b96 : ¬ v 96 := u3x1 h.g30.c3862 (neg2 b215) b63
  have b17 : v 17 := u4x0 (d8017 v h) b235 b41 b49
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b21 : ¬ v 21 := u4x1 h.g5.c480 (neg2 b17) (neg2 b57) (neg2 b61)
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  exact u3x3 h.g32.c4032 (neg2 b242) (neg2 b75) b21

theorem d14038 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 235 ∨ v 127 ∨ v 62 ∨ v 216 ∨ v 336 ∨ v 308 ∨ v 332 ∨ ¬ v 13 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b335 : ¬ v 335 := u2x0 h.g51.c7042 b216
  have b331 : ¬ v 331 := u2x0 h.g51.c7009 b216
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u5x0 (d14036 v h) (neg2 b13) b4 (neg2 b61) (neg2 b1)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b57 : v 57 := u4x0 (d14033 v h) b4 (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b279 : ¬ v 279 := u3x0 h.g46.c6580 (neg2 b194) b4
  have b305 : v 305 := u5x2 (d9995 v h) b4 (neg2 b194) b308 b2
  have b18 : v 18 := u5x0 h.g35.c4459 b127 (neg2 b158) (neg2 b194) b235
  have b144 : ¬ v 144 := u3x1 h.g48.c6800 (neg2 b305) b14
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b333 : ¬ v 333 := u2x0 h.g51.c7026 b144
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b280 : ¬ v 280 := u3x0 h.g46.c6592 (neg2 b252) b14
  have b58 : ¬ v 58 := u8x2 (d14019 v h) (neg2 b18) b67 (neg2 b157) b68 b10 (neg2 b61) (neg2 b1)
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  exact u5x5 h.g20.c2836 b58 b69 b62 b71 b72

theorem d14039 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 194 ∨ v 230 ∨ ¬ v 13 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  exact u7x7 (d14020 v h) b230 b14 (neg2 b13) b194 b12 (neg2 b11) b122

theorem d14040 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 62 ∨ ¬ v 244 ∨ ¬ v 47 ∨ ¬ v 13 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b216 : ¬ v 216 := u7x0 (d14037 v h) (neg2 b244) (neg2 b47) (neg2 b13) b4 (neg2 b61) (neg2 b1)
  have b335 : ¬ v 335 := u2x0 h.g51.c7042 b216
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b336 : ¬ v 336 := u3x0 h.g51.c7055 (neg2 b244) b10
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b57 : v 57 := u4x0 (d14033 v h) b4 (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b332 : ¬ v 332 := u3x0 h.g51.c7022 (neg2 b244) b9
  have b41 : ¬ v 41 := u4x2 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b47)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : ¬ v 156 := u5x0 (d14036 v h) (neg2 b13) b4 (neg2 b61) (neg2 b1)
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b5 : ¬ v 5 := u6x0 (d14010 v h) (neg2 b47) b230 (neg2 b13) (neg2 b3) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b194 : ¬ v 194 := u12x0 (d14038 v h) b235 b127 b62 b216 b336 b308 b332 (neg2 b13) b4 (neg2 b61) (neg2 b1)
  have b11 : ¬ v 11 := u6x0 (d14039 v h) b194 b230 (neg2 b13) (neg2 b3) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b333 : v 333 := u5x1 h.g51.c7058 (neg2 b71) b334 b335 b336
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b144 : v 144 := u2x1 h.g51.c7026 (neg2 b333)
  have b59 : ¬ v 59 := u9x2 (d13404 v h) b67 b41 (neg2 b3) (neg2 b6) b5 b68 (neg2 b61) (neg2 b1)
  have b96 : v 96 := u2x1 h.g32.c4037 (neg2 b243)
  have b73 : v 73 := u5x1 h.g21.c2924 b59 b62 b63 (neg2 b96)
  have b143 : ¬ v 143 := u3x0 h.g25.c3398 (neg2 b96) b63
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b141 : v 141 := u4x1 h.g25.c3399 (neg2 b144) b142 b143
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  exact u3x3 h.g25.c3378 (neg2 b141) (neg2 b73) b23

theorem d14041 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 47 ∨ ¬ v 13 ∨ ¬ v 57 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b43 : ¬ v 43 := u4x2 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b47)
  exact u5x5 h.g37.c4714 b6 b122 b43 (neg2 b199) b59

theorem d14042 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 47 ∨ ¬ v 13 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b57 : v 57 := u4x0 (d14033 v h) b4 (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b5 : ¬ v 5 := u6x0 (d14041 v h) (neg2 b47) (neg2 b13) (neg2 b57) (neg2 b3) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b41 : ¬ v 41 := u4x2 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b47)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : ¬ v 156 := u5x0 (d14036 v h) (neg2 b13) b4 (neg2 b61) (neg2 b1)
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b336 : ¬ v 336 := u3x0 h.g51.c7055 (neg2 b244) b10
  have b62 : v 62 := u8x1 (d14040 v h) (neg2 b276) (neg2 b244) (neg2 b47) (neg2 b13) b4 (neg2 b61) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g2.c173 (neg2 b1) (neg2 b57) (neg2 b62)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b194 : ¬ v 194 := u7x0 (d14006 v h) b336 (neg2 b71) b11 b10 b4 b2
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g8.c751 (neg2 b45) (neg2 b46) (neg2 b61) (neg2 b62)

theorem d14043 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 13 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : v 57 := u4x0 (d14033 v h) b4 (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u6x0 (d14041 v h) (neg2 b47) (neg2 b13) (neg2 b57) (neg2 b3) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : ¬ v 244 := u6x0 (d14042 v h) (neg2 b47) (neg2 b13) b4 (neg2 b61) (neg2 b1)
  exact u2x2 h.g46.c6553 (neg2 b276) b244

theorem d14044 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u4x0 (d14033 v h) b4 (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b47 : ¬ v 47 := u5x0 (d14043 v h) (neg2 b13) b4 (neg2 b61) (neg2 b1)
  have b194 : v 194 := u5x3 h.g43.c5849 b14 b122 b47 b63
  have b216 : ¬ v 216 := u5x3 h.g43.c5852 b14 b122 b47 b63
  have b55 : v 55 := u5x3 h.g43.c5855 b14 b122 b47 b63
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b11 : v 11 := u5x0 (d10312 v h) (neg2 b276) b307 b306 (neg2 b70)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b54 : ¬ v 54 := u4x2 h.g2.c166 (neg2 b11) (neg2 b13) (neg2 b55)
  have b332 : ¬ v 332 := u3x0 h.g51.c7022 (neg2 b244) b9
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b336 : ¬ v 336 := u3x0 h.g51.c7055 (neg2 b244) b10
  have b46 : v 46 := u5x2 h.g41.c5528 b12 b122 b54 b230
  have b5 : ¬ v 5 := u6x0 (d13657 v h) (neg2 b46) (neg2 b3) (neg2 b11) (neg2 b57) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  exact u12x12 (d14038 v h) (neg2 b194) b235 b127 b62 b216 b336 b308 b332 (neg2 b13) b4 (neg2 b61) (neg2 b1)

theorem d14045 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 308 ∨ v 62 ∨ v 354 ∨ v 58 ∨ v 298 ∨ v 299 ∨ v 4 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b384 : ¬ v 384 := u3x0 h.g56.c7450 (neg2 b194) b58
  have b300 : ¬ v 300 := u3x0 h.g48.c6754 (neg2 b194) b58
  have b305 : v 305 := u5x2 (d9995 v h) b4 (neg2 b194) b308 b2
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b140 : v 140 := u2x1 h.g48.c6794 (neg2 b305)
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b382 : ¬ v 382 := u3x0 h.g56.c7438 (neg2 b140) b62
  exact u4x4 h.g56.c7456 (neg2 b96) b382 b383 b384

theorem d14046 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 18 ∨ v 127 ∨ v 63 ∨ v 41 ∨ v 47 ∨ v 58 ∨ v 13 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b349 : v 349 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b189 : ¬ v 189 := u3x1 h.g52.c7159 (neg2 b349) b41
  have b39 : v 39 := u5x1 h.g43.c5825 b13 b47 (neg2 b216) b63
  have b23 : v 23 := u5x0 h.g43.c5933 b127 b47 (neg2 b216) b63
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  exact u4x4 h.g4.c404 (neg2 b18) (neg2 b23) (neg2 b34) (neg2 b39)

theorem d14047 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 276 ∨ v 47 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b13 : ¬ v 13 := u4x0 (d14044 v h) b4 (neg2 b61) (neg2 b1)
  have b58 : ¬ v 58 := u4x1 (d13925 v h) b13 (neg2 b61) (neg2 b1)
  have b57 : v 57 := u4x0 (d14033 v h) b4 (neg2 b61) (neg2 b1)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b299 : ¬ v 299 := u2x0 h.g48.c6744 b172
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b194 : ¬ v 194 := u9x0 (d14045 v h) b308 b62 b354 b58 b298 b299 b4 b2
  have b14 : v 14 := u5x0 h.g43.c5847 b122 b47 b194 b230
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b93 : ¬ v 93 := u5x1 h.g20.c2869 b58 b62 b63 b72
  have b45 : v 45 := u5x2 h.g40.c5198 b10 b122 b194 (neg2 b244)
  have b41 : ¬ v 41 := u4x0 h.g8.c732 (neg2 b45) (neg2 b57) (neg2 b61)
  have b252 : ¬ v 252 := u3x1 h.g46.c6559 (neg2 b276) b13
  have b350 : ¬ v 350 := u2x0 h.g52.c7166 b252
  have b332 : ¬ v 332 := u3x0 h.g51.c7022 (neg2 b244) b9
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b18 : v 18 := u5x0 (d13890 v h) b155 b5 b13 (neg2 b1)
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b349 : ¬ v 349 := u9x0 (d14046 v h) (neg2 b18) b127 b63 b41 b47 b58 b13 b2
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b21 : v 21 := u3x2 h.g32.c4032 (neg2 b242) (neg2 b75)
  have b216 : v 216 := u2x1 h.g53.c7216 (neg2 b356)
  have b17 : ¬ v 17 := u4x0 h.g5.c480 (neg2 b21) (neg2 b57) (neg2 b61)
  have b34 : v 34 := u8x0 (d13793 v h) b235 (neg2 b244) (neg2 b21) b10 b58 (neg2 b61) b2
  have b39 : v 39 := u5x1 h.g43.c5825 b13 b47 (neg2 b216) b63
  have b33 : v 33 := u7x1 (d8403 v h) b68 b66 (neg2 b34) (neg2 b18) b17 b67
  exact u4x4 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d14048 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 47 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : v 57 := u4x0 (d14033 v h) b4 (neg2 b61) (neg2 b1)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b13 : ¬ v 13 := u4x0 (d14044 v h) b4 (neg2 b61) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b58 : ¬ v 58 := u4x1 (d13925 v h) b13 (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b299 : ¬ v 299 := u2x0 h.g48.c6744 b172
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b194 : ¬ v 194 := u9x0 (d14045 v h) b308 b62 b354 b58 b298 b299 b4 b2
  have b5 : v 5 := u6x0 (d14047 v h) (neg2 b276) b47 b4 (neg2 b61) (neg2 b1)
  exact u6x6 (d13648 v h) (neg2 b5) b230 b194 (neg2 b3) (neg2 b11) (neg2 b1)

theorem d14049 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 11 ∨ ¬ v 57 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b5 : v 5 := u3x2 h.g46.c6548 (neg2 b275) (neg2 b199)
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  exact u6x6 (d13657 v h) (neg2 b5) (neg2 b46) (neg2 b3) (neg2 b11) (neg2 b57) (neg2 b1)

theorem d14050 (v : Nat → Prop) (h : Inputs v) : v 216 ∨ v 93 ∨ v 350 ∨ v 354 ∨ v 348 ∨ v 58 ∨ v 155 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b216 : ¬ v 216 := fun z => rejected (Or.inl z)
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b349 : ¬ v 349 := u2x0 h.g52.c7158 b216
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  exact u3x3 h.g26.c3489 (neg2 b157) (neg2 b96) b58

theorem d14051 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ ¬ v 216 ∨ v 93 ∨ v 235 ∨ v 127 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 244 ∨ v 355 ∨ v 94 ∨ v 354 ∨ ¬ v 57 ∨ v 241 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : ¬ v 96 := fun z => rejected (Or.inl z)
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b21 : v 21 := u3x2 h.g32.c4032 (neg2 b242) (neg2 b75)
  have b59 : v 59 := u3x2 h.g53.c7219 (neg2 b356) (neg2 b199)
  have b23 : ¬ v 23 := u4x1 h.g5.c444 (neg2 b21) (neg2 b45) (neg2 b47)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b163 : v 163 := u5x2 h.g43.c5913 b23 b127 (neg2 b216) b235
  exact u3x3 (d12717 v h) (neg2 b163) b261 b6

theorem d14052 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b10 : ¬ v 10 := u4x0 (d14002 v h) b4 (neg2 b61) (neg2 b1)
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b299 : ¬ v 299 := u2x0 h.g48.c6744 b172
  have b57 : v 57 := u4x0 (d14033 v h) b4 (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b13 : ¬ v 13 := u4x0 (d14044 v h) b4 (neg2 b61) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b58 : ¬ v 58 := u4x1 (d13925 v h) b13 (neg2 b61) (neg2 b1)
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b275 : ¬ v 275 := u5x0 (d14049 v h) (neg2 b11) (neg2 b57) (neg2 b3) (neg2 b1)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b252 : ¬ v 252 := u3x1 h.g46.c6559 (neg2 b276) b13
  have b47 : v 47 := u5x1 (d14048 v h) (neg2 b276) b4 (neg2 b61) (neg2 b1)
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b350 : ¬ v 350 := u2x0 h.g52.c7166 b252
  have b194 : ¬ v 194 := u9x0 (d14045 v h) b308 b62 b354 b58 b298 b299 b4 b2
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b45 : v 45 := u5x2 h.g40.c5198 b10 b122 b194 (neg2 b244)
  have b5 : ¬ v 5 := u6x0 (d13648 v h) b230 b194 (neg2 b3) (neg2 b11) (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g8.c752 (neg2 b45) (neg2 b47) (neg2 b61)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b93 : ¬ v 93 := u5x1 h.g20.c2869 b58 b62 b63 b72
  have b216 : v 216 := u8x0 (d14050 v h) b93 b350 b354 b348 b58 b155 b2
  have b384 : ¬ v 384 := u3x0 h.g56.c7455 (neg2 b216) b63
  have b96 : v 96 := u15x0 (d14051 v h) (neg2 b216) b93 b235 b127 (neg2 b45) (neg2 b47) (neg2 b244) b355 b94 b354 (neg2 b57) b241 (neg2 b3) (neg2 b1)
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  exact u5x5 h.g44.c6174 b16 b122 b48 b194 b64

theorem d14053 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 155 ∨ v 63 ∨ ¬ v 216 ∨ v 58 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b384 : ¬ v 384 := u3x0 h.g56.c7455 (neg2 b216) b63
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b57 : v 57 := u2x1 (d8087 v h) (neg2 b382)
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b10 : ¬ v 10 := u4x1 h.g4.c340 (neg2 b3) (neg2 b57) (neg2 b61)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b59 : v 59 := u5x0 h.g21.c2924 b73 b62 b63 (neg2 b96)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b14 : v 14 := u5x3 h.g11.c1182 b6 b10 (neg2 b70) b16
  have b23 : v 23 := u5x0 h.g43.c5915 b127 b163 (neg2 b216) b63
  exact u4x4 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b18) (neg2 b23)

theorem d14054 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 275 ∨ v 194 ∨ ¬ v 59 ∨ ¬ v 69 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b10 : ¬ v 10 := u4x1 h.g4.c340 (neg2 b3) (neg2 b57) (neg2 b61)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b278 : ¬ v 278 := u2x0 h.g46.c6570 b172
  have b280 : v 280 := u5x4 h.g46.c6594 (neg2 b69) b277 b278 b279
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6586 (neg2 b280)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b45 : v 45 := u5x2 h.g40.c5198 b10 b122 b194 (neg2 b244)
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  exact u4x4 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b59) (neg2 b61)

theorem d14055 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 33 ∨ v 57 ∨ v 5 ∨ ¬ v 59 ∨ ¬ v 88 ∨ v 68 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b41 : ¬ v 41 := u5x1 (d14004 v h) (neg2 b11) b57 (neg2 b61) (neg2 b1)
  have b35 : ¬ v 35 := u4x0 h.g8.c687 (neg2 b37) (neg2 b59) (neg2 b61)
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b43 : ¬ v 43 := u4x0 h.g8.c743 (neg2 b45) (neg2 b59) (neg2 b61)
  have b198 : v 198 := u7x2 (d11410 v h) b6 (neg2 b70) b19 b195 (neg2 b199) b105
  exact u3x3 h.g29.c3753 (neg2 b198) (neg2 b88) b43

theorem d14056 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 35 ∨ ¬ v 6 ∨ v 33 ∨ v 57 ∨ v 5 ∨ v 318 ∨ v 224 ∨ v 221 ∨ v 63 ∨ ¬ v 216 ∨ v 222 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b41 : v 41 := u6x2 (d11087 v h) (neg2 b1) b43 b35 (neg2 b6) (neg2 b3)
  have b225 : v 225 := u5x4 h.g36.c4685 b5 b35 b43 (neg2 b199)
  have b11 : ¬ v 11 := u5x0 (d14004 v h) (neg2 b41) b57 (neg2 b61) (neg2 b1)
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b163 : ¬ v 163 := u7x6 (d10157 v h) b35 b33 b318 b346 b374 (neg2 b225)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b17 : v 17 := u3x2 h.g30.c3908 (neg2 b223) (neg2 b75)
  have b23 : v 23 := u5x0 h.g43.c5915 b127 b163 (neg2 b216) b63
  exact u4x4 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17) (neg2 b23)

theorem d14057 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 318 ∨ v 194 ∨ ¬ v 59 ∨ ¬ v 88 ∨ v 68 ∨ v 229 ∨ v 224 ∨ v 221 ∨ ¬ v 69 ∨ v 63 ∨ ¬ v 216 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b222 : ¬ v 222 := u2x0 h.g30.c3897 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b57 : ¬ v 57 := u7x0 (d14054 v h) b275 b194 (neg2 b59) (neg2 b69) (neg2 b61) (neg2 b1)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b6 : v 6 := u9x0 (d14055 v h) b33 b57 b5 (neg2 b59) (neg2 b88) b68 (neg2 b61) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b43 : v 43 := u14x0 (d14056 v h) b35 (neg2 b6) b33 b57 b5 b318 b224 b221 b63 (neg2 b216) b222 (neg2 b61) (neg2 b1)
  have b230 : v 230 := u7x3 (d13370 v h) b57 (neg2 b43) (neg2 b6) b58 (neg2 b61) (neg2 b1)
  have b45 : ¬ v 45 := u4x1 h.g8.c743 (neg2 b43) (neg2 b59) (neg2 b61)
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b228 : v 228 := u5x3 h.g31.c3954 (neg2 b230) b226 b227 b229
  have b67 : v 67 := u5x3 h.g17.c2141 b41 b45 b66 b68
  exact u3x3 h.g31.c3939 (neg2 b228) (neg2 b67) b2

theorem d14058 (v : Nat → Prop) (h : Inputs v) : v 155 ∨ v 63 ∨ ¬ v 216 ∨ v 354 ∨ v 58 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b155 : ¬ v 155 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b93 : ¬ v 93 := u5x1 h.g20.c2869 b58 b62 b63 b72
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b69 : v 69 := u5x1 h.g20.c2842 b58 b62 b63 b72
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b96 : ¬ v 96 := u8x0 (d14053 v h) b155 b63 (neg2 b216) b58 b62 (neg2 b61) (neg2 b1)
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b156 : ¬ v 156 := u5x3 (d13143 v h) b58 b93 b96 b101
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b59 : v 59 := u3x2 h.g53.c7219 (neg2 b356) (neg2 b199)
  have b194 : ¬ v 194 := u3x1 h.g53.c7218 (neg2 b356) b58
  have b212 : ¬ v 212 := u3x1 h.g53.c7222 (neg2 b356) b62
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  have b5 : v 5 := u15x0 (d14057 v h) b318 b194 (neg2 b59) (neg2 b88) b68 b229 b224 b221 (neg2 b69) b63 (neg2 b216) b58 (neg2 b61) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b230 : v 230 := u6x1 (d13648 v h) (neg2 b5) b194 (neg2 b3) (neg2 b11) (neg2 b1)
  have b228 : v 228 := u5x3 h.g31.c3954 (neg2 b230) b226 b227 b229
  have b18 : v 18 := u3x2 h.g31.c3941 (neg2 b228) (neg2 b75)
  have b67 : ¬ v 67 := u3x1 h.g31.c3939 (neg2 b228) b2
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  exact u7x7 (d8403 v h) b68 b33 b66 (neg2 b34) (neg2 b18) b17 b67

theorem d14059 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 11 ∨ ¬ v 5 ∨ v 320 ∨ ¬ v 86 ∨ v 245 ∨ v 384 ∨ v 58 ∨ v 62 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b230 : v 230 := u6x1 (d13648 v h) (neg2 b5) b194 (neg2 b3) (neg2 b11) (neg2 b1)
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b43 : ¬ v 43 := u8x0 (d13994 v h) (neg2 b59) (neg2 b42) (neg2 b5) b12 (neg2 b11) b57 b122
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b228 : v 228 := u5x3 h.g31.c3954 (neg2 b230) b226 b227 b229
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b18 : v 18 := u3x2 h.g31.c3941 (neg2 b228) (neg2 b75)
  have b322 : v 322 := u4x3 h.g50.c6942 (neg2 b86) b320 b321
  have b22 : ¬ v 22 := u4x1 h.g5.c431 (neg2 b18) (neg2 b42) (neg2 b46)
  have b248 : v 248 := u2x1 h.g50.c6934 (neg2 b322)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d14060 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 320 ∨ v 106 ∨ ¬ v 86 ∨ v 300 ∨ v 384 ∨ ¬ v 69 ∨ v 93 ∨ v 58 ∨ v 62 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b57 : v 57 := u11x0 (d14059 v h) (neg2 b11) (neg2 b5) b320 (neg2 b86) b245 b384 b58 b62 (neg2 b3) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b46 : ¬ v 46 := u6x1 (d13657 v h) (neg2 b5) (neg2 b3) (neg2 b11) (neg2 b57) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b194 : v 194 := u5x3 h.g41.c5524 b12 b122 b46 b62
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b18 : v 18 := u5x0 h.g35.c4452 b127 b163 (neg2 b194) b58
  have b198 : ¬ v 198 := u3x0 h.g29.c3754 (neg2 b96) b59
  have b19 : ¬ v 19 := u4x1 h.g5.c428 (neg2 b18) (neg2 b42) (neg2 b43)
  exact u7x7 (d11410 v h) b6 (neg2 b70) b198 b19 b195 (neg2 b199) b105

theorem d14061 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 107 ∨ v 384 ∨ v 63 ∨ v 58 ∨ v 62 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b93 : ¬ v 93 := u5x1 h.g20.c2869 b58 b62 b63 b72
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b73 : v 73 := u5x1 h.g21.c2924 b59 b62 b63 (neg2 b96)
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b145 : ¬ v 145 := u3x0 h.g25.c3403 (neg2 b73) b24
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  exact u4x4 h.g25.c3424 (neg2 b148) b145 b146 b147

theorem d14062 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 59 ∨ v 67 ∨ v 275 ∨ v 127 ∨ ¬ v 69 ∨ v 354 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b194 : v 194 := u7x2 (d14054 v h) (neg2 b57) b275 (neg2 b59) (neg2 b69) (neg2 b61) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b34 : v 34 := u5x1 h.g35.c4434 b2 (neg2 b158) (neg2 b194) b58
  have b18 : v 18 := u5x0 h.g35.c4461 b127 (neg2 b158) (neg2 b194) b58
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b68 : v 68 := u7x0 (d8403 v h) b33 b66 (neg2 b34) (neg2 b18) b17 b67
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  exact u3x3 h.g32.c4038 (neg2 b243) (neg2 b68) b9

theorem d14063 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 216 ∨ v 354 ∨ v 58 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b93 : ¬ v 93 := u5x1 h.g20.c2869 b58 b62 b63 b72
  have b69 : v 69 := u5x1 h.g20.c2842 b58 b62 b63 b72
  have b384 : ¬ v 384 := u3x0 h.g56.c7455 (neg2 b216) b63
  have b300 : ¬ v 300 := u3x0 h.g48.c6758 (neg2 b216) b63
  have b328 : ¬ v 328 := u3x0 h.g50.c6990 (neg2 b216) b63
  have b155 : v 155 := u8x0 (d14058 v h) b63 (neg2 b216) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b106 : ¬ v 106 := u3x1 (d13133 v h) (neg2 b155) b101
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : ¬ v 41 := u4x2 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b42)
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b5 : ¬ v 5 := u12x0 (d14060 v h) b320 b106 (neg2 b86) b300 b384 (neg2 b69) b93 b58 b62 (neg2 b3) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b59 : v 59 := u8x0 (d14061 v h) (neg2 b107) b384 b63 b58 b62 (neg2 b3) (neg2 b1)
  have b57 : ¬ v 57 := u10x0 (d14062 v h) (neg2 b59) b67 b275 b127 (neg2 b69) b354 b58 (neg2 b61) (neg2 b1)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b356 : v 356 := u6x1 (d9168 v h) b58 b328 b384 b57 (neg2 b158)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b212 : ¬ v 212 := u3x1 h.g53.c7222 (neg2 b356) b62
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b321 : ¬ v 321 := u2x0 h.g50.c6926 b212
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b115 : ¬ v 115 := u3x0 h.g23.c3216 (neg2 b95) b57
  have b322 : v 322 := u4x3 h.g50.c6942 (neg2 b86) b320 b321
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b248 : v 248 := u2x1 h.g50.c6934 (neg2 b322)
  have b225 : ¬ v 225 := u3x1 h.g50.c6935 (neg2 b322) b41
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b38 : ¬ v 38 := u7x0 (d10216 v h) b194 (neg2 b42) (neg2 b4) (neg2 b248) (neg2 b34) b122
  have b375 : ¬ v 375 := u3x0 h.g55.c7379 (neg2 b248) b38
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b35 : ¬ v 35 := u4x0 h.g8.c687 (neg2 b37) (neg2 b59) (neg2 b61)
  have b153 : v 153 := u5x2 h.g36.c4667 b5 b35 (neg2 b199) b225
  have b373 : v 373 := u7x3 (d10702 v h) b35 b113 b375 (neg2 b107) b114 (neg2 b199)
  exact u3x3 h.g55.c7358 (neg2 b373) (neg2 b153) b33

theorem d14064 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 34 ∨ v 115 ∨ v 67 ∨ v 5 ∨ ¬ v 107 ∨ v 321 ∨ v 194 ∨ ¬ v 59 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : ¬ v 41 := u4x2 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b42)
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b322 : v 322 := u4x3 h.g50.c6942 (neg2 b86) b320 b321
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b248 : v 248 := u2x1 h.g50.c6934 (neg2 b322)
  have b225 : ¬ v 225 := u3x1 h.g50.c6935 (neg2 b322) b41
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b38 : ¬ v 38 := u7x0 (d10216 v h) b194 (neg2 b42) (neg2 b4) (neg2 b248) (neg2 b34) b122
  have b375 : ¬ v 375 := u3x0 h.g55.c7379 (neg2 b248) b38
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b35 : ¬ v 35 := u4x0 h.g8.c687 (neg2 b37) (neg2 b59) (neg2 b61)
  have b153 : v 153 := u5x2 h.g36.c4667 b5 b35 (neg2 b199) b225
  have b373 : v 373 := u7x3 (d10702 v h) b35 b113 b375 (neg2 b107) b114 (neg2 b199)
  exact u3x3 h.g55.c7358 (neg2 b373) (neg2 b153) b33

theorem d14065 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 107 ∨ v 106 ∨ v 321 ∨ v 194 ∨ ¬ v 69 ∨ ¬ v 95 ∨ ¬ v 59 ∨ ¬ v 63 ∨ ¬ v 216 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3481 (neg2 b95) b58
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b57 : ¬ v 57 := u7x0 (d14054 v h) b275 b194 (neg2 b59) (neg2 b69) (neg2 b61) (neg2 b1)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b115 : ¬ v 115 := u3x0 h.g23.c3216 (neg2 b95) b57
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b86 : ¬ v 86 := u11x0 (d14064 v h) (neg2 b34) b115 b67 b5 (neg2 b107) b321 b194 (neg2 b59) (neg2 b61) (neg2 b1)
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b6 : v 6 := u9x0 (d14055 v h) b33 b57 b5 (neg2 b59) (neg2 b88) b68 (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b41 : v 41 := u9x1 (d13404 v h) b67 (neg2 b59) (neg2 b3) (neg2 b6) b5 b68 (neg2 b61) (neg2 b1)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b213 : ¬ v 213 := u3x0 h.g30.c3841 (neg2 b69) b14
  have b11 : ¬ v 11 := u5x0 (d14004 v h) (neg2 b41) b57 (neg2 b61) (neg2 b1)
  have b215 : v 215 := u4x3 h.g30.c3863 (neg2 b216) b213 b214
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b47 : v 47 := u3x2 h.g30.c3861 (neg2 b215) (neg2 b88)
  exact u4x4 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41) (neg2 b47)

theorem d14066 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 194 ∨ ¬ v 59 ∨ ¬ v 63 ∨ ¬ v 216 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d13393 v h) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b13 : ¬ v 13 := u4x1 h.g2.c185 (neg2 b5) (neg2 b59) (neg2 b63)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6551 (neg2 b216) b13
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b230 : v 230 := u6x1 (d13648 v h) (neg2 b5) b194 (neg2 b3) (neg2 b11) (neg2 b1)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  exact u3x3 h.g46.c6555 (neg2 b276) (neg2 b230) b2

theorem d14067 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 321 ∨ v 194 ∨ ¬ v 69 ∨ ¬ v 95 ∨ ¬ v 59 ∨ ¬ v 63 ∨ ¬ v 216 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : ¬ v 5 := u8x0 (d14066 v h) b194 (neg2 b59) (neg2 b63) (neg2 b216) b58 (neg2 b61) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u13x1 (d14065 v h) b5 b106 b321 b194 (neg2 b69) (neg2 b95) (neg2 b59) (neg2 b63) (neg2 b216) b58 (neg2 b61) (neg2 b1)
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d14069 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 95 ∨ v 384 ∨ v 383 ∨ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  exact u4x4 h.g56.c7456 (neg2 b96) b382 b383 b384

theorem d14070 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 59 ∨ v 354 ∨ v 58 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b69 : v 69 := u5x1 h.g20.c2836 b58 b62 b71 b72
  exact u10x10 (d14062 v h) (neg2 b57) (neg2 b59) b67 b275 b127 (neg2 b69) b354 b58 (neg2 b61) (neg2 b1)

theorem d14071 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 5 ∨ ¬ v 59 ∨ ¬ v 63 ∨ ¬ v 216 ∨ v 58 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b69 : v 69 := u5x1 h.g20.c2836 b58 b62 b71 b72
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b23 : v 23 := u3x2 h.g45.c6485 (neg2 b267) (neg2 b216)
  have b21 : ¬ v 21 := u4x0 h.g6.c500 (neg2 b23) (neg2 b61) (neg2 b63)
  have b19 : ¬ v 19 := u4x0 h.g5.c493 (neg2 b23) (neg2 b59) (neg2 b63)
  have b198 : v 198 := u7x2 (d11410 v h) b6 (neg2 b70) b19 b195 (neg2 b199) b105
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b17 : v 17 := u5x0 h.g12.c1331 b21 b66 (neg2 b75) b68
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  exact u4x4 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d14072 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 228 ∨ ¬ v 6 ∨ v 57 ∨ ¬ v 59 ∨ ¬ v 63 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b43 : v 43 := u6x1 (d11087 v h) (neg2 b1) b41 b35 (neg2 b6) (neg2 b3)
  have b230 : v 230 := u7x3 (d13370 v h) b57 (neg2 b43) (neg2 b6) b58 (neg2 b61) (neg2 b1)
  have b47 : ¬ v 47 := u4x1 h.g8.c745 (neg2 b43) (neg2 b59) (neg2 b63)
  have b45 : ¬ v 45 := u4x1 h.g8.c743 (neg2 b43) (neg2 b59) (neg2 b61)
  have b229 : v 229 := u5x4 h.g31.c3954 (neg2 b230) b226 b227 b228
  have b68 : v 68 := u5x4 h.g17.c2147 b41 b45 b66 b47
  exact u3x3 h.g31.c3947 (neg2 b229) (neg2 b68) b2

theorem d14073 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 6 ∨ v 275 ∨ v 57 ∨ ¬ v 59 ∨ ¬ v 63 ∨ v 58 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b384 : v 384 := u5x2 (d14069 v h) b57 b95 b383 b94
  have b212 : ¬ v 212 := u3x1 h.g56.c7454 (neg2 b384) b62
  have b41 : v 41 := u9x0 (d14072 v h) b228 (neg2 b6) b57 (neg2 b59) (neg2 b63) b58 (neg2 b61) (neg2 b1)
  have b11 : ¬ v 11 := u5x0 (d14004 v h) (neg2 b41) b57 (neg2 b61) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b176 : ¬ v 176 := u7x0 (d13437 v h) b62 (neg2 b4) (neg2 b34) b189 b11 b261
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b9 : ¬ v 9 := u4x0 h.g2.c192 (neg2 b13) (neg2 b61) (neg2 b63)
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  exact u2x2 h.g46.c6529 (neg2 b273) b136

theorem d14074 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 216 ∨ v 354 ∨ v 58 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : v 63 := u7x0 (d14063 v h) (neg2 b216) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u7x0 (d14070 v h) (neg2 b59) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b5 : ¬ v 5 := u8x0 (d14066 v h) b194 (neg2 b59) (neg2 b63) (neg2 b216) b58 (neg2 b61) (neg2 b1)
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b6 : v 6 := u9x0 (d14071 v h) b5 (neg2 b59) (neg2 b63) (neg2 b216) b58 b62 (neg2 b61) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b95 : v 95 := u10x0 (d14073 v h) (neg2 b6) b275 b57 (neg2 b59) (neg2 b63) b58 b62 (neg2 b61) (neg2 b1)
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b69 : v 69 := u5x1 h.g20.c2839 b58 b62 (neg2 b95) b72
  have b115 : ¬ v 115 := u3x0 h.g23.c3216 (neg2 b95) b57
  have b212 : ¬ v 212 := u3x1 h.g53.c7222 (neg2 b356) b62
  have b321 : ¬ v 321 := u2x0 h.g50.c6926 b212
  have b106 : v 106 := u11x0 (d14067 v h) b321 b194 (neg2 b69) (neg2 b95) (neg2 b59) (neg2 b63) (neg2 b216) b58 (neg2 b61) (neg2 b1)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d14075 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ v 354 ∨ v 58 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b63 : v 63 := u7x0 (d14063 v h) (neg2 b216) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b59 : ¬ v 59 := u7x0 (d14074 v h) (neg2 b216) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b10 : ¬ v 10 := u4x1 h.g4.c340 (neg2 b3) (neg2 b57) (neg2 b61)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b307 : ¬ v 307 := u3x0 h.g48.c6816 (neg2 b216) b14
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6551 (neg2 b216) b13
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b140 : ¬ v 140 := u3x1 h.g56.c7438 (neg2 b382) b62
  exact u2x2 h.g48.c6794 (neg2 b305) b140

theorem d14076 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 273 ∨ ¬ v 57 ∨ v 216 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b275 : ¬ v 275 := u5x0 (d14049 v h) (neg2 b11) (neg2 b57) (neg2 b3) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6559 (neg2 b252) b13
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d14077 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 354 ∨ v 58 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b216 : ¬ v 216 := u6x0 (d14075 v h) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b63 : ¬ v 63 := u6x0 (d14076 v h) b273 (neg2 b57) b216 (neg2 b3) (neg2 b1)
  have b69 : v 69 := u5x1 h.g20.c2842 b58 b62 b63 b72
  have b73 : v 73 := u5x1 h.g21.c2924 b59 b62 b63 (neg2 b96)
  have b145 : ¬ v 145 := u3x0 h.g25.c3402 (neg2 b69) b16
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b147 : v 147 := u4x3 h.g25.c3424 (neg2 b148) b145 b146
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  exact u3x3 h.g25.c3419 (neg2 b147) (neg2 b75) b24

theorem d14078 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ v 63 ∨ v 189 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b345 : v 345 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b180 : v 180 := u2x1 h.g52.c7125 (neg2 b345)
  have b153 : ¬ v 153 := u3x1 h.g52.c7126 (neg2 b345) b33
  have b14 : v 14 := u3x1 (d12719 v h) (neg2 b180) b261
  have b13 : v 13 := u8x2 (d13705 v h) b189 (neg2 b14) b63 b153 (neg2 b4) b58 b2
  exact u4x4 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3) (neg2 b14)

theorem d14079 (v : Nat → Prop) (h : Inputs v) : v 225 ∨ v 153 ∨ v 280 ∨ v 9 ∨ v 277 ∨ ¬ v 69 ∨ ¬ v 34 ∨ v 189 ∨ ¬ v 59 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : ¬ v 225 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b10 : ¬ v 10 := u4x1 h.g3.c262 (neg2 b4) (neg2 b34) (neg2 b37)
  have b35 : ¬ v 35 := u4x0 h.g8.c687 (neg2 b37) (neg2 b59) (neg2 b61)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b5 : v 5 := u5x0 h.g36.c4667 b35 b153 (neg2 b199) b225
  have b278 : ¬ v 278 := u2x0 h.g46.c6570 b172
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b279 : v 279 := u5x3 h.g46.c6594 (neg2 b69) b277 b278 b280
  exact u3x3 h.g46.c6581 (neg2 b279) (neg2 b199) b6

theorem d14080 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 348 ∨ v 41 ∨ v 321 ∨ v 93 ∨ v 216 ∨ v 354 ∨ v 58 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b155 : v 155 := u8x6 (d14050 v h) b216 b93 b350 b354 b348 b58 b2
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  exact u2x2 h.g25.c3466 (neg2 b155) b86

theorem d14081 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 41 ∨ v 345 ∨ v 113 ∨ v 321 ∨ v 116 ∨ ¬ v 34 ∨ v 194 ∨ v 346 ∨ ¬ v 4 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b322 : v 322 := u4x3 h.g50.c6942 (neg2 b86) b320 b321
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b248 : v 248 := u2x1 h.g50.c6934 (neg2 b322)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b38 : ¬ v 38 := u7x0 (d10216 v h) b194 (neg2 b42) (neg2 b4) (neg2 b248) (neg2 b34) b122
  have b347 : v 347 := u4x3 h.g52.c7149 (neg2 b83) b345 b346
  exact u3x3 h.g52.c7147 (neg2 b347) (neg2 b248) b38

theorem d14082 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 9 ∨ v 277 ∨ ¬ v 69 ∨ v 63 ∨ v 321 ∨ v 152 ∨ v 116 ∨ v 189 ∨ v 194 ∨ v 93 ∨ ¬ v 59 ∨ v 216 ∨ v 354 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b345 : ¬ v 345 := u6x0 (d14078 v h) b63 b189 b58 (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b143 : ¬ v 143 := u3x0 h.g25.c3398 (neg2 b96) b63
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b346 : ¬ v 346 := u2x0 h.g52.c7133 b216
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b47 : v 47 := u5x2 h.g43.c5849 b14 b122 b194 b63
  have b144 : ¬ v 144 := u4x0 h.g25.c3399 b141 b142 b143
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b41 : ¬ v 41 := u4x2 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b47)
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b280 : ¬ v 280 := u3x0 h.g46.c6592 (neg2 b252) b14
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b225 : ¬ v 225 := u9x0 (d14080 v h) b348 b41 b321 b93 b216 b354 b58 b2
  have b153 : v 153 := u11x1 (d14079 v h) b225 b280 b9 b277 (neg2 b69) (neg2 b34) b189 (neg2 b59) (neg2 b61) (neg2 b1)
  have b86 : ¬ v 86 := u11x0 (d14081 v h) b41 b345 b113 b321 b116 (neg2 b34) b194 b346 (neg2 b4) b2
  have b150 : ¬ v 150 := u2x0 h.g25.c3433 b86
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b151 : v 151 := u5x3 h.g25.c3457 (neg2 b153) b149 b150 b152
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b17 : v 17 := u3x2 h.g25.c3444 (neg2 b151) (neg2 b75)
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  exact u4x4 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17) (neg2 b18)

theorem d14083 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 345 ∨ v 321 ∨ v 57 ∨ v 216 ∨ v 354 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inl z))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b346 : ¬ v 346 := u2x0 h.g52.c7133 b216
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b41 : ¬ v 41 := u5x1 (d14004 v h) (neg2 b11) b57 (neg2 b61) (neg2 b1)
  have b86 : ¬ v 86 := u11x0 (d14081 v h) b41 b345 b113 b321 b116 (neg2 b34) b194 b346 (neg2 b4) b2
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b350 : v 350 := u8x2 (d14050 v h) b216 b93 b354 b348 b58 b155 b2
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b252 : v 252 := u2x1 h.g52.c7166 (neg2 b350)
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  have b251 : v 251 := u4x3 h.g33.c4095 (neg2 b252) b249 b250
  have b68 : v 68 := u7x0 (d8403 v h) b33 b66 (neg2 b34) (neg2 b18) b17 b67
  exact u3x3 h.g32.c4088 (neg2 b251) (neg2 b68) b13

theorem d14085 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 13 ∨ ¬ v 69 ∨ v 63 ∨ v 321 ∨ v 152 ∨ v 116 ∨ v 189 ∨ v 194 ∨ v 93 ∨ ¬ v 59 ∨ v 216 ∨ v 354 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b277 : v 277 := u17x2 (d14082 v h) (neg2 b13) b9 (neg2 b69) b63 b321 b152 b116 b189 b194 b93 (neg2 b59) b216 b354 b58 (neg2 b61) (neg2 b1)
  exact u2x2 h.g46.c6562 (neg2 b277) b136

theorem d14086 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 354 ∨ v 58 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b59 : v 59 := u6x0 (d14077 v h) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u7x0 (d14070 v h) (neg2 b59) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b216 : ¬ v 216 := u6x0 (d14075 v h) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b384 : v 384 := u5x2 (d14069 v h) b57 b95 b383 b94
  have b212 : ¬ v 212 := u3x1 h.g56.c7454 (neg2 b384) b62
  have b321 : ¬ v 321 := u2x0 h.g50.c6926 b212
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b152 : ¬ v 152 := u3x0 h.g25.c3456 (neg2 b96) b57
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b346 : ¬ v 346 := u2x0 h.g52.c7133 b216
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b69 : v 69 := u5x1 h.g20.c2842 b58 b62 b63 b72
  have b345 : ¬ v 345 := u6x0 (d14078 v h) b63 b189 b58 (neg2 b61) (neg2 b1)
  have b13 : v 13 := u9x0 (d14083 v h) b345 b321 b57 b216 b354 b58 (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b47 : v 47 := u5x2 h.g43.c5849 b14 b122 b194 b63
  have b41 : ¬ v 41 := u4x2 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b47)
  have b86 : ¬ v 86 := u11x0 (d14081 v h) b41 b345 b113 b321 b116 (neg2 b34) b194 b346 (neg2 b4) b2
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b9 : v 9 := u16x0 (d14085 v h) (neg2 b13) (neg2 b69) b63 b321 b152 b116 b189 b194 b93 (neg2 b59) b216 b354 b58 (neg2 b61) (neg2 b1)
  have b45 : ¬ v 45 := u4x2 h.g1.c136 (neg2 b9) (neg2 b13) (neg2 b47)
  have b230 : ¬ v 230 := u7x2 (d14030 v h) (neg2 b156) b58 b45 b41 b227 b2
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d14087 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 354 ∨ v 58 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : v 63 := u6x0 (d14086 v h) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b59 : v 59 := u6x0 (d14077 v h) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u7x0 (d14070 v h) (neg2 b59) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b216 : ¬ v 216 := u6x0 (d14075 v h) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b9 : ¬ v 9 := u4x0 h.g2.c192 (neg2 b13) (neg2 b61) (neg2 b63)
  have b5 : ¬ v 5 := u4x0 h.g2.c185 (neg2 b13) (neg2 b59) (neg2 b63)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b6 : ¬ v 6 := u10x1 (d14073 v h) b95 b275 b57 (neg2 b59) (neg2 b63) b58 b62 (neg2 b61) (neg2 b1)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  exact u6x6 (d14039 v h) (neg2 b11) b194 b230 (neg2 b13) (neg2 b3) (neg2 b1)

theorem d14088 (v : Nat → Prop) (h : Inputs v) : v 354 ∨ v 58 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b354 : ¬ v 354 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b216 : ¬ v 216 := u6x0 (d14075 v h) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b59 : v 59 := u6x0 (d14077 v h) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u7x0 (d14070 v h) (neg2 b59) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b384 : v 384 := u5x2 (d14069 v h) b57 b95 b383 b94
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b212 : ¬ v 212 := u3x1 h.g56.c7454 (neg2 b384) b62
  have b321 : ¬ v 321 := u2x0 h.g50.c6926 b212
  have b13 : ¬ v 13 := u6x0 (d14087 v h) b354 b58 b62 (neg2 b61) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b345 : v 345 := u9x1 (d14083 v h) b13 b321 b57 b216 b354 b58 (neg2 b61) (neg2 b1)
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b41 : ¬ v 41 := u5x1 (d14004 v h) (neg2 b11) b57 (neg2 b61) (neg2 b1)
  have b180 : v 180 := u2x1 h.g52.c7125 (neg2 b345)
  have b225 : ¬ v 225 := u9x0 (d14080 v h) b348 b41 b321 b93 b216 b354 b58 b2
  have b14 : v 14 := u3x1 (d12719 v h) (neg2 b180) b261
  have b39 : v 39 := u5x1 h.g43.c5811 b13 (neg2 b180) b189 b225
  exact u4x4 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34) (neg2 b39)

theorem d14089 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 69 ∨ v 14 ∨ ¬ v 57 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g4.c340 (neg2 b3) (neg2 b57) (neg2 b61)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b76 : v 76 := u5x4 h.g11.c1180 b6 b10 (neg2 b70) b14
  have b194 : v 194 := u7x2 (d14054 v h) (neg2 b57) b275 (neg2 b59) (neg2 b69) (neg2 b61) (neg2 b1)
  have b34 : v 34 := u5x1 h.g35.c4434 b2 (neg2 b158) (neg2 b194) b58
  have b18 : v 18 := u5x0 h.g35.c4461 b127 (neg2 b158) (neg2 b194) b58
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b198 : v 198 := u7x2 (d11410 v h) b6 (neg2 b70) b19 b195 (neg2 b199) b105
  exact u3x3 h.g29.c3750 (neg2 b198) (neg2 b76) b19

theorem d14090 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 33 ∨ ¬ v 34 ∨ v 127 ∨ v 243 ∨ ¬ v 84 ∨ v 9 ∨ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b18 : v 18 := u5x0 h.g35.c4461 b127 (neg2 b158) (neg2 b194) b58
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b21 : v 21 := u3x2 h.g32.c4032 (neg2 b242) (neg2 b75)
  have b67 : ¬ v 67 := u3x1 h.g32.c4030 (neg2 b242) b9
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  exact u5x5 h.g15.c1817 b33 b37 b66 b67 (neg2 b84)

theorem d14091 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 107 ∨ v 127 ∨ v 59 ∨ ¬ v 95 ∨ v 243 ∨ ¬ v 84 ∨ ¬ v 13 ∨ ¬ v 57 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b194 : ¬ v 194 := u9x0 (d14090 v h) b33 (neg2 b34) b127 b243 (neg2 b84) b9 b58 (neg2 b1)
  have b47 : v 47 := u5x2 h.g43.c5849 b14 b122 b194 b63
  have b5 : ¬ v 5 := u6x0 (d14041 v h) (neg2 b47) (neg2 b13) (neg2 b57) (neg2 b3) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b198 : v 198 := u6x1 (d13605 v h) (neg2 b95) b195 b105 b59 (neg2 b1)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b35 : v 35 := u3x2 h.g29.c3752 (neg2 b198) (neg2 b84)
  exact u4x4 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34) (neg2 b35)

theorem d14092 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b354 : v 354 := u5x0 (d14088 v h) b58 b62 (neg2 b61) (neg2 b1)
  have b144 : v 144 := u2x1 h.g53.c7200 (neg2 b354)
  have b57 : v 57 := u2x1 (d8080 v h) (neg2 b354)
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b93 : ¬ v 93 := u5x1 h.g20.c2869 b58 b62 b63 b72
  have b69 : v 69 := u5x1 h.g20.c2842 b58 b62 b63 b72
  have b141 : ¬ v 141 := u3x0 h.g25.c3377 (neg2 b69) b14
  have b143 : v 143 := u4x3 h.g25.c3399 (neg2 b144) b141 b142
  have b84 : v 84 := u2x1 h.g25.c3391 (neg2 b143)
  have b96 : ¬ v 96 := u3x1 h.g25.c3398 (neg2 b143) b63
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b156 : ¬ v 156 := u5x3 (d13143 v h) b58 b93 b96 b101
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b59 : ¬ v 59 := u7x0 (d14089 v h) (neg2 b69) b14 (neg2 b57) b58 (neg2 b61) (neg2 b1)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b127 : ¬ v 127 := u3x1 h.g53.c7203 (neg2 b354) b59
  have b107 : ¬ v 107 := u8x1 (d14061 v h) b59 b384 b63 b58 b62 (neg2 b3) (neg2 b1)
  have b34 : ¬ v 34 := u12x0 (d14091 v h) b107 b127 b59 (neg2 b95) b243 (neg2 b84) (neg2 b13) (neg2 b57) b58 (neg2 b61) (neg2 b1)
  have b194 : ¬ v 194 := u5x3 h.g35.c4434 b2 b34 (neg2 b158) b58
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b47 : v 47 := u5x2 h.g43.c5849 b14 b122 b194 b63
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b5 : ¬ v 5 := u6x0 (d14041 v h) (neg2 b47) (neg2 b13) (neg2 b57) (neg2 b3) (neg2 b1)
  have b106 : ¬ v 106 := u3x1 (d13133 v h) (neg2 b155) b101
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d14093 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 176 ∨ v 34 ∨ v 59 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b11 : ¬ v 11 := u4x1 h.g0.c5 (neg2 b1) (neg2 b3) (neg2 b12)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b58 : v 58 := u4x0 (d14092 v h) b62 (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b153 : ¬ v 153 := u4x1 (d13273 v h) b59 b57 (neg2 b199)
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b41 : ¬ v 41 := u4x2 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b47)
  have b5 : ¬ v 5 := u6x1 (d13993 v h) b59 (neg2 b47) b57 (neg2 b61) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b38 : ¬ v 38 := u4x3 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35)
  have b189 : v 189 := u5x3 h.g41.c5479 b11 b38 b153 b62
  have b54 : v 54 := u5x3 h.g41.c5494 b11 b38 (neg2 b176) b62
  have b225 : ¬ v 225 := u3x1 (d10349 v h) (neg2 b189) b41
  have b50 : ¬ v 50 := u4x2 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b54)
  exact u5x5 h.g35.c4435 b2 b34 (neg2 b158) b50 b225

theorem d14094 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 194 ∨ v 34 ∨ v 59 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b58 : v 58 := u4x0 (d14092 v h) b62 (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b11 : ¬ v 11 := u4x1 h.g0.c5 (neg2 b1) (neg2 b3) (neg2 b12)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b47 : ¬ v 47 := u7x0 (d14093 v h) (neg2 b176) b34 b59 b62 (neg2 b61) (neg2 b1)
  have b63 : v 63 := u5x4 h.g43.c5849 b14 b122 b47 b194
  have b230 : v 230 := u5x4 h.g43.c5847 b14 b122 b47 b194
  have b9 : ¬ v 9 := u4x0 h.g2.c192 (neg2 b13) (neg2 b61) (neg2 b63)
  have b50 : v 50 := u5x3 h.g35.c4436 b2 b34 (neg2 b158) (neg2 b230)
  have b68 : ¬ v 68 := u7x6 (d13588 v h) b9 b206 b242 b172 b241 b205
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d14095 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ ¬ v 63 ∨ v 227 ∨ v 34 ∨ v 228 ∨ ¬ v 58 ∨ ¬ v 4 ∨ ¬ v 3 ∨ ¬ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b229 : v 229 := u5x4 h.g31.c3954 (neg2 b230) b226 b227 b228
  have b50 : v 50 := u5x3 h.g35.c4436 b2 b34 (neg2 b158) (neg2 b230)
  have b68 : ¬ v 68 := u3x1 h.g31.c3947 (neg2 b229) b2
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  have b55 : ¬ v 55 := u4x1 h.g9.c768 (neg2 b50) (neg2 b58) (neg2 b63)
  exact u5x5 h.g19.c2472 b49 b53 b66 b55 b68

theorem d14096 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 227 ∨ v 194 ∨ v 34 ∨ v 228 ∨ v 14 ∨ ¬ v 58 ∨ ¬ v 4 ∨ ¬ v 3 ∨ ¬ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u10x0 (d14095 v h) (neg2 b63) b227 b34 b228 (neg2 b58) (neg2 b4) (neg2 b3) (neg2 b61) b2
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  exact u4x4 h.g8.c752 (neg2 b45) (neg2 b47) (neg2 b61) (neg2 b63)

theorem d14097 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 24 ∨ v 23 ∨ v 63 ∨ v 64 ∨ ¬ v 16 ∨ v 34 ∨ v 163 ∨ ¬ v 13 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b55 : v 55 := u5x3 h.g43.c5918 b23 b127 b163 b63
  have b56 : v 56 := u5x3 h.g44.c6243 b24 b127 b163 b64
  have b49 : ¬ v 49 := u4x2 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b55)
  have b50 : ¬ v 50 := u4x2 h.g3.c321 (neg2 b4) (neg2 b16) (neg2 b56)
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  exact u4x4 (d10029 v h) b50 (neg2 b225) b49 b2

theorem d14098 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 34 ∨ v 59 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b58 : v 58 := u4x0 (d14092 v h) b62 (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b176 : ¬ v 176 := u7x0 (d14094 v h) b194 b34 b59 b62 (neg2 b61) (neg2 b1)
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b383 : v 383 := u5x3 (d14069 v h) b57 b95 b384 b94
  have b184 : v 184 := u2x1 h.g56.c7440 (neg2 b383)
  have b16 : v 16 := u3x1 (d12731 v h) (neg2 b184) b261
  have b64 : ¬ v 64 := u4x3 h.g4.c349 (neg2 b4) (neg2 b16) (neg2 b58)
  have b63 : ¬ v 63 := u11x0 (d14096 v h) b227 b194 b34 b228 b14 (neg2 b58) (neg2 b4) (neg2 b3) (neg2 b61) b2
  have b47 : v 47 := u5x2 h.g43.c5849 b14 b122 b194 b63
  have b73 : v 73 := u5x1 h.g21.c2924 b59 b62 b63 (neg2 b96)
  have b5 : ¬ v 5 := u6x1 (d13993 v h) b59 (neg2 b47) b57 (neg2 b61) (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b127 : v 127 := u11x0 (d14097 v h) b24 b23 b63 b64 (neg2 b16) b34 b163 (neg2 b13) (neg2 b4) (neg2 b1)
  exact u2x2 (d8048 v h) (neg2 b127) b5

theorem d14099 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 225 ∨ v 59 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b153 : ¬ v 153 := u4x1 (d13273 v h) b59 b57 (neg2 b199)
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b16 : v 16 := u5x4 h.g11.c1182 b6 b10 (neg2 b70) b14
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b64 : ¬ v 64 := u4x3 h.g4.c349 (neg2 b4) (neg2 b16) (neg2 b58)
  have b40 : ¬ v 40 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b33)
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  exact u5x5 h.g44.c6129 b15 b40 b153 b189 b64

theorem d14100 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 59 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b58 : v 58 := u4x0 (d14092 v h) b62 (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b153 : ¬ v 153 := u4x1 (d13273 v h) b59 b57 (neg2 b199)
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b194 : v 194 := u6x0 (d14098 v h) b34 b59 b62 (neg2 b61) (neg2 b1)
  have b225 : v 225 := u5x4 h.g35.c4432 b2 b34 (neg2 b158) (neg2 b194)
  have b33 : v 33 := u5x1 (d10235 v h) (neg2 b194) b34 b153 b2
  have b5 : ¬ v 5 := u7x0 (d14099 v h) (neg2 b33) (neg2 b225) b59 (neg2 b58) (neg2 b61) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b76 : v 76 := u5x4 h.g11.c1180 b6 b10 (neg2 b70) b14
  exact u7x7 (d11629 v h) b5 b6 (neg2 b1) b57 (neg2 b76) b105 (neg2 b33)

theorem d14101 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 37 ∨ v 33 ∨ ¬ v 34 ∨ v 153 ∨ v 59 ∨ v 14 ∨ v 10 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b6 : ¬ v 6 := u4x1 h.g3.c260 (neg2 b4) (neg2 b34) (neg2 b35)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b16 : v 16 := u5x4 h.g11.c1182 b6 b10 (neg2 b70) b14
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b40 : ¬ v 40 := u4x3 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34)
  exact u5x5 h.g15.c1818 b33 b37 b66 b67 b40

theorem d14102 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b58 : v 58 := u4x0 (d14092 v h) b62 (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b153 : ¬ v 153 := u4x1 (d13273 v h) b59 b57 (neg2 b199)
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b34 : v 34 := u5x0 (d14100 v h) b59 b62 (neg2 b61) (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b5 : v 5 := u10x0 (d14101 v h) b37 b33 (neg2 b34) b153 b59 b14 b10 (neg2 b4) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b16 : v 16 := u5x4 h.g11.c1182 b6 b10 (neg2 b70) b14
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b64 : ¬ v 64 := u4x3 h.g4.c349 (neg2 b4) (neg2 b16) (neg2 b58)
  have b40 : ¬ v 40 := u4x3 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34)
  have b189 : v 189 := u5x3 h.g44.c6129 b15 b40 b153 b64
  have b39 : v 39 := u5x3 h.g15.c1824 b33 b37 b66 b40
  have b67 : v 67 := u5x3 h.g15.c1818 b33 b37 b66 b40
  have b17 : v 17 := u4x1 (d7998 v h) (neg2 b189) b57 b163
  have b63 : ¬ v 63 := u4x3 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b58)
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b73 : v 73 := u5x1 h.g21.c2925 b59 b62 b63 b64
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  exact u5x5 h.g12.c1403 b18 (neg2 b73) b22 (neg2 b75) b72

theorem d14103 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b58 : v 58 := u4x0 (d14092 v h) b62 (neg2 b61) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b59 : v 59 := u4x0 (d14102 v h) b62 (neg2 b61) (neg2 b1)
  have b6 : ¬ v 6 := u4x1 h.g4.c344 (neg2 b4) (neg2 b58) (neg2 b59)
  have b76 : v 76 := u5x4 h.g11.c1180 b6 b10 (neg2 b70) b14
  have b16 : v 16 := u5x4 h.g11.c1182 b6 b10 (neg2 b70) b14
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b40 : ¬ v 40 := u4x3 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b83 : ¬ v 83 := u5x3 h.g15.c1821 b33 b37 b66 b40
  have b67 : v 67 := u5x3 h.g15.c1818 b33 b37 b66 b40
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b41 : ¬ v 41 := u5x1 (d14004 v h) (neg2 b11) b57 (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c183 (neg2 b5) (neg2 b59) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b21 : v 21 := u8x6 (d13541 v h) (neg2 b67) b9 b241 b205 b133 b169 (neg2 b76)
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b84 : ¬ v 84 := u9x0 (d10768 v h) b206 b170 b242 b241 b205 b169 b136 b37
  have b18 : ¬ v 18 := u4x0 h.g5.c486 (neg2 b21) (neg2 b58) (neg2 b61)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b155 : v 155 := u6x4 (d12146 v h) b18 b154 (neg2 b158) (neg2 b76) (neg2 b75)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  exact u3x3 h.g23.c3206 (neg2 b114) (neg2 b86) b41

theorem d14104 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 5 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b59 : v 59 := u4x0 (d14102 v h) b62 (neg2 b61) (neg2 b1)
  have b58 : v 58 := u4x0 (d14092 v h) b62 (neg2 b61) (neg2 b1)
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b34 : ¬ v 34 := u4x0 (d14103 v h) b62 (neg2 b61) (neg2 b1)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u4x1 h.g4.c344 (neg2 b4) (neg2 b58) (neg2 b59)
  have b16 : v 16 := u5x4 h.g11.c1182 b6 b10 (neg2 b70) b14
  have b64 : ¬ v 64 := u4x3 h.g4.c349 (neg2 b4) (neg2 b16) (neg2 b58)
  have b76 : v 76 := u5x4 h.g11.c1180 b6 b10 (neg2 b70) b14
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b127 : v 127 := u11x0 (d14097 v h) b24 b23 b63 b64 (neg2 b16) b34 b163 (neg2 b13) (neg2 b4) (neg2 b1)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  exact u5x5 h.g24.c3291 (neg2 b127) b123 b124 b125 b126

theorem d14105 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b58 : v 58 := u4x0 (d14092 v h) b62 (neg2 b61) (neg2 b1)
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b59 : v 59 := u4x0 (d14102 v h) b62 (neg2 b61) (neg2 b1)
  have b6 : ¬ v 6 := u4x1 h.g4.c344 (neg2 b4) (neg2 b58) (neg2 b59)
  have b16 : v 16 := u5x4 h.g11.c1182 b6 b10 (neg2 b70) b14
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b81 : v 81 := u5x0 (d14104 v h) (neg2 b5) b62 (neg2 b61) (neg2 b1)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b38 : v 38 := u5x2 h.g16.c1977 b35 (neg2 b81) b39 b40
  have b105 : ¬ v 105 := u3x0 h.g22.c3131 (neg2 b81) b35
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  exact u4x4 (d7862 v h) b72 b71 b2 b11

theorem d14106 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b58 : v 58 := u4x0 (d14092 v h) b62 (neg2 b61) (neg2 b1)
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b59 : v 59 := u4x0 (d14102 v h) b62 (neg2 b61) (neg2 b1)
  have b6 : ¬ v 6 := u4x1 h.g4.c344 (neg2 b4) (neg2 b58) (neg2 b59)
  have b16 : v 16 := u5x4 h.g11.c1182 b6 b10 (neg2 b70) b14
  have b76 : v 76 := u5x4 h.g11.c1180 b6 b10 (neg2 b70) b14
  have b34 : ¬ v 34 := u4x0 (d14103 v h) b62 (neg2 b61) (neg2 b1)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b5 : ¬ v 5 := u4x0 (d14105 v h) b62 (neg2 b61) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b33 : ¬ v 33 := u7x6 (d11629 v h) b5 b6 (neg2 b1) b57 (neg2 b76) b105
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b41 : ¬ v 41 := u5x1 (d14004 v h) (neg2 b11) b57 (neg2 b61) (neg2 b1)
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b69 : v 69 := u5x1 h.g12.c1378 b18 b22 (neg2 b75) b24
  have b209 : v 209 := u8x2 (d11785 v h) b22 b173 b137 b138 (neg2 b75) b245 (neg2 b76)
  exact u3x3 h.g29.c3816 (neg2 b209) (neg2 b69) b12

theorem d14107 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 16 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b62 : v 62 := u3x0 (d14106 v h) (neg2 b61) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b9 : ¬ v 9 := u4x0 h.g2.c191 (neg2 b11) (neg2 b61) (neg2 b62)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b194 : v 194 := u6x1 (d14039 v h) (neg2 b11) b230 (neg2 b13) (neg2 b3) (neg2 b1)
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b18 : v 18 := u5x0 h.g35.c4459 b127 (neg2 b158) (neg2 b194) b235
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  have b24 : ¬ v 24 := u4x3 h.g2.c209 (neg2 b4) (neg2 b16) (neg2 b18)
  exact u5x5 h.g12.c1333 b17 b21 b66 (neg2 b75) b24

theorem d14108 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 17 ∨ v 11 ∨ v 338 ∨ v 33 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b62 : v 62 := u3x0 (d14106 v h) (neg2 b61) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b22 : ¬ v 22 := u4x1 h.g6.c499 (neg2 b21) (neg2 b61) (neg2 b62)
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b19 : ¬ v 19 := u7x0 (d13130 v h) b68 (neg2 b21) b67 (neg2 b6) b5 b66
  have b38 : ¬ v 38 := u4x1 h.g8.c695 (neg2 b37) (neg2 b61) (neg2 b62)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b84 : ¬ v 84 := u9x0 (d11333 v h) b140 b173 b174 b246 b245 b38 b210 b209
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b225 : ¬ v 225 := u3x1 h.g51.c7084 (neg2 b340) b17
  have b248 : ¬ v 248 := u3x1 h.g51.c7089 (neg2 b340) b22
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b319 : ¬ v 319 := u2x0 h.g50.c6909 b248
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b153 : v 153 := u5x2 h.g36.c4667 b5 b35 (neg2 b199) b225
  have b317 : v 317 := u4x1 h.g50.c6917 (neg2 b82) b318 b319
  exact u3x3 h.g49.c6894 (neg2 b317) (neg2 b153) b33

theorem d14109 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 13 ∨ ¬ v 16 ∨ v 33 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b11 : ¬ v 11 := u6x0 (d14107 v h) (neg2 b13) (neg2 b16) b5 (neg2 b61) (neg2 b1)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b21 : ¬ v 21 := u8x0 (d14108 v h) b17 b11 b338 b33 b5 (neg2 b61) (neg2 b1)
  have b24 : v 24 := u5x4 h.g12.c1333 b17 b21 b66 (neg2 b75)
  have b68 : v 68 := u5x4 h.g12.c1331 b17 b21 b66 (neg2 b75)
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b22 : v 22 := u5x1 (d8301 v h) b11 b209 (neg2 b68) b5
  exact u4x4 h.g2.c223 (neg2 b12) (neg2 b16) (neg2 b22) (neg2 b24)

theorem d14110 (v : Nat → Prop) (h : Inputs v) : v 337 ∨ v 19 ∨ v 24 ∨ v 18 ∨ v 309 ∨ v 338 ∨ v 148 ∨ ¬ v 16 ∨ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b337 : ¬ v 337 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b235 : ¬ v 235 := u10x0 (d9309 v h) (neg2 b199) b310 b366 b338 b19 b365 b337 b309 b5
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b256 : ¬ v 256 := u3x1 h.g52.c7090 (neg2 b340) b24
  have b56 : ¬ v 56 := u4x3 h.g3.c321 (neg2 b4) (neg2 b16) (neg2 b50)
  have b184 : v 184 := u4x1 h.g44.c6072 b148 b220 b256
  exact u5x5 h.g44.c6250 b24 b127 (neg2 b184) b56 b235

theorem d14111 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 16 ∨ v 33 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b62 : v 62 := u3x0 (d14106 v h) (neg2 b61) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b11 : ¬ v 11 := u6x0 (d14107 v h) (neg2 b13) (neg2 b16) b5 (neg2 b61) (neg2 b1)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b17 : v 17 := u7x0 (d14109 v h) (neg2 b13) (neg2 b16) b33 b5 (neg2 b61) (neg2 b1)
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b337 : v 337 := u11x0 (d14110 v h) b19 b24 b18 b309 b338 b148 (neg2 b16) b5 (neg2 b4) (neg2 b1)
  have b144 : v 144 := u2x1 h.g51.c7059 (neg2 b337)
  have b143 : v 143 := u4x3 h.g25.c3399 (neg2 b144) b141 b142
  have b84 : v 84 := u2x1 h.g25.c3391 (neg2 b143)
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b38 : ¬ v 38 := u4x1 h.g8.c695 (neg2 b37) (neg2 b61) (neg2 b62)
  have b247 : ¬ v 247 := u3x0 h.g32.c4067 (neg2 b84) b38
  have b211 : ¬ v 211 := u3x0 h.g30.c3835 (neg2 b84) b38
  have b12 : v 12 := u8x0 (d14005 v h) b211 b247 (neg2 b71) b140 b209 b245 b261
  have b57 : ¬ v 57 := u4x2 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b62)
  have b58 : ¬ v 58 := u4x2 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b62)
  have b59 : ¬ v 59 := u4x2 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b62)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d14112 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 33 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b13 : ¬ v 13 := u6x0 (d14111 v h) (neg2 b16) b33 b5 (neg2 b61) (neg2 b1)
  have b74 : v 74 := u4x0 (d7879 v h) b13 b5 b15
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b24 : v 24 := u4x0 (d10805 v h) (neg2 b74) (neg2 b75) b15
  exact u4x4 h.g2.c209 (neg2 b4) (neg2 b16) (neg2 b18) (neg2 b24)

theorem d14113 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 18 ∨ v 33 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b16 : ¬ v 16 := u5x0 (d14112 v h) b33 b5 (neg2 b61) (neg2 b1)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b383 : ¬ v 383 := u2x0 h.g56.c7440 b184
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b62 : v 62 := u3x0 (d14106 v h) (neg2 b61) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b58 : ¬ v 58 := u4x1 (d13925 v h) b13 (neg2 b61) (neg2 b1)
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b9 : ¬ v 9 := u4x0 h.g2.c191 (neg2 b11) (neg2 b61) (neg2 b62)
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b41 : ¬ v 41 := u5x1 (d14004 v h) (neg2 b11) b57 (neg2 b61) (neg2 b1)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b19 : ¬ v 19 := u6x0 (d13763 v h) b5 (neg2 b59) b57 (neg2 b18) b2
  have b49 : v 49 := u5x3 h.g34.c4283 b17 b33 b41 b57
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b50 : ¬ v 50 := u4x3 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b49)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b332 : ¬ v 332 := u3x0 h.g51.c7022 (neg2 b244) b9
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  exact u7x7 (d8403 v h) b68 b33 b66 (neg2 b34) (neg2 b18) b17 b67

theorem d14114 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 6 ∨ ¬ v 13 ∨ v 17 ∨ ¬ v 24 ∨ v 33 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b62 : v 62 := u3x0 (d14106 v h) (neg2 b61) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b41 : ¬ v 41 := u5x1 (d14004 v h) (neg2 b11) b57 (neg2 b61) (neg2 b1)
  have b49 : v 49 := u5x3 h.g34.c4283 b17 b33 b41 b57
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b53 : v 53 := u5x1 h.g19.c2571 b50 b54 b55 b72
  have b56 : v 56 := u5x4 h.g19.c2600 b51 b73 b54 b55
  have b76 : v 76 := u5x4 h.g19.c2598 b51 b73 b54 b55
  have b21 : ¬ v 21 := u4x0 h.g5.c473 (neg2 b24) (neg2 b53) (neg2 b56)
  exact u5x5 h.g12.c1332 b17 b21 b66 (neg2 b75) (neg2 b76)

theorem d14115 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 24 ∨ v 33 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b16 : ¬ v 16 := u5x0 (d14112 v h) b33 b5 (neg2 b61) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b13 : v 13 := u6x0 (d14113 v h) (neg2 b18) b33 b5 (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b6 : v 6 := u5x0 h.g10.c1128 b73 (neg2 b70) b14 b16
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b11 : ¬ v 11 := u8x0 (d14114 v h) (neg2 b6) (neg2 b13) b17 (neg2 b24) b33 (neg2 b61) (neg2 b1)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b21 : ¬ v 21 := u8x0 (d14108 v h) b17 b11 b338 b33 b5 (neg2 b61) (neg2 b1)
  have b68 : v 68 := u5x4 h.g12.c1331 b17 b21 b66 (neg2 b75)
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b22 : v 22 := u5x1 (d8301 v h) b11 b209 (neg2 b68) b5
  exact u4x4 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18) (neg2 b22)

theorem d14116 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 13 ∨ ¬ v 24 ∨ v 33 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b18 : ¬ v 18 := u6x0 (d14115 v h) (neg2 b24) b33 b5 (neg2 b61) (neg2 b1)
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b16 : ¬ v 16 := u5x0 (d14112 v h) b33 b5 (neg2 b61) (neg2 b1)
  have b62 : v 62 := u3x0 (d14106 v h) (neg2 b61) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u5x0 h.g10.c1128 b73 (neg2 b70) b14 b16
  have b11 : ¬ v 11 := u8x0 (d14114 v h) (neg2 b6) (neg2 b13) b17 (neg2 b24) b33 (neg2 b61) (neg2 b1)
  have b21 : ¬ v 21 := u8x0 (d14108 v h) b17 b11 b338 b33 b5 (neg2 b61) (neg2 b1)
  have b68 : v 68 := u5x4 h.g12.c1331 b17 b21 b66 (neg2 b75)
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b57 : ¬ v 57 := u4x2 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b62)
  have b58 : ¬ v 58 := u4x2 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b62)
  have b59 : ¬ v 59 := u4x2 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b62)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d14117 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 24 ∨ v 33 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u6x0 (d14115 v h) (neg2 b24) b33 b5 (neg2 b61) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b16 : ¬ v 16 := u5x0 (d14112 v h) b33 b5 (neg2 b61) (neg2 b1)
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b62 : v 62 := u3x0 (d14106 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b17 : v 17 := u7x0 (d14116 v h) (neg2 b13) (neg2 b24) b33 b5 (neg2 b61) (neg2 b1)
  have b15 : ¬ v 15 := u4x1 h.g0.c35 (neg2 b1) (neg2 b17) (neg2 b24)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b71 : ¬ v 71 := u8x0 (d11615 v h) b184 b254 b218 b148 b217 b16 b253
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b9 : ¬ v 9 := u4x0 h.g2.c191 (neg2 b11) (neg2 b61) (neg2 b62)
  have b230 : v 230 := u6x2 (d14039 v h) (neg2 b11) b194 (neg2 b13) (neg2 b3) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d14118 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 33 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b62 : v 62 := u3x0 (d14106 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b18 : ¬ v 18 := u6x0 (d14115 v h) (neg2 b24) b33 b5 (neg2 b61) (neg2 b1)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b13 : ¬ v 13 := u6x0 (d14117 v h) (neg2 b24) b33 b5 (neg2 b61) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b155 : v 155 := u5x1 (d13890 v h) b18 b5 b13 (neg2 b1)
  have b76 : v 76 := u4x0 (d7877 v h) b74 b13 b5
  have b15 : v 15 := u4x3 (d7879 v h) b74 b13 b5
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b17 : ¬ v 17 := u4x2 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b24)
  have b41 : ¬ v 41 := u5x1 (d14004 v h) (neg2 b11) b57 (neg2 b61) (neg2 b1)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  exact u5x5 (d11743 v h) b17 (neg2 b75) b114 b113 (neg2 b76)

theorem d14119 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 33 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b62 : v 62 := u3x0 (d14106 v h) (neg2 b61) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b58 : ¬ v 58 := u4x1 (d13925 v h) b13 (neg2 b61) (neg2 b1)
  have b18 : ¬ v 18 := u6x1 (d14113 v h) b13 b33 b5 (neg2 b61) (neg2 b1)
  have b155 : v 155 := u5x1 (d13890 v h) b18 b5 b13 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b9 : ¬ v 9 := u4x0 h.g2.c191 (neg2 b11) (neg2 b61) (neg2 b62)
  have b50 : v 50 := u5x3 h.g35.c4464 b18 b127 (neg2 b158) b58
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b106 : ¬ v 106 := u3x1 (d13133 v h) (neg2 b155) b101
  have b41 : ¬ v 41 := u5x1 (d14004 v h) (neg2 b11) b57 (neg2 b61) (neg2 b1)
  have b68 : ¬ v 68 := u5x4 h.g10.c928 b5 b9 b74 b13
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  exact u4x4 h.g8.c710 (neg2 b42) (neg2 b45) (neg2 b50) (neg2 b53)

theorem d14120 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 33 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : v 13 := u5x0 (d14119 v h) b33 b5 (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b16 : ¬ v 16 := u5x0 (d14112 v h) b33 b5 (neg2 b61) (neg2 b1)
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b24 : ¬ v 24 := u5x0 (d14118 v h) b33 b5 (neg2 b61) (neg2 b1)
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b382 : ¬ v 382 := u2x0 h.g55.c7432 b148
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b62 : v 62 := u3x0 (d14106 v h) (neg2 b61) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b9 : ¬ v 9 := u4x0 h.g2.c191 (neg2 b11) (neg2 b61) (neg2 b62)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b163 : v 163 := u5x2 h.g44.c6238 b24 b127 (neg2 b220) b235
  have b194 : v 194 := u6x1 (d14039 v h) (neg2 b11) b230 (neg2 b13) (neg2 b3) (neg2 b1)
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b59 : v 59 := u7x6 (d9241 v h) (neg2 b163) (neg2 b199) b382 b354 b326 b93
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  exact u4x4 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58) (neg2 b59)

theorem d14121 (v : Nat → Prop) (h : Inputs v) : v 256 ∨ v 33 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : ¬ v 256 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b11 : ¬ v 11 := u5x0 (d14120 v h) b33 b5 (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b13 : v 13 := u5x0 (d14119 v h) b33 b5 (neg2 b61) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b16 : ¬ v 16 := u5x0 (d14112 v h) b33 b5 (neg2 b61) (neg2 b1)
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b24 : ¬ v 24 := u5x0 (d14118 v h) b33 b5 (neg2 b61) (neg2 b1)
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b68 : ¬ v 68 := u5x0 h.g53.c7257 b357 b358 b359 b360
  have b267 : ¬ v 267 := u3x0 h.g45.c6486 (neg2 b220) b24
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  exact u8x8 (d14108 v h) (neg2 b21) b17 b11 b338 b33 b5 (neg2 b61) (neg2 b1)

theorem d14122 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b16 : ¬ v 16 := u5x0 (d14112 v h) b33 b5 (neg2 b61) (neg2 b1)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b24 : ¬ v 24 := u5x0 (d14118 v h) b33 b5 (neg2 b61) (neg2 b1)
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b11 : ¬ v 11 := u5x0 (d14120 v h) b33 b5 (neg2 b61) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b256 : v 256 := u5x0 (d14121 v h) b33 b5 (neg2 b61) (neg2 b1)
  have b253 : v 253 := u4x1 h.g33.c4120 (neg2 b256) b254 b255
  have b93 : v 93 := u2x1 h.g33.c4096 (neg2 b253)
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b58 : ¬ v 58 := u4x3 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  exact u4x4 h.g48.c6760 (neg2 b93) b298 b299 b300

theorem d14124 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 39 ∨ v 34 ∨ ¬ v 33 ∨ ¬ v 62 ∨ ¬ v 61 ∨ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b37 : ¬ v 37 := u4x1 h.g8.c676 (neg2 b33) (neg2 b57) (neg2 b61)
  have b38 : ¬ v 38 := u4x1 h.g8.c677 (neg2 b33) (neg2 b57) (neg2 b62)
  exact u5x5 h.g16.c1921 b34 b37 b38 b39 b72

theorem d14125 (v : Nat → Prop) (h : Inputs v) : v 113 ∨ v 375 ∨ v 35 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : ¬ v 113 := fun z => rejected (Or.inl z)
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b33 : v 33 := u4x0 (d14122 v h) b5 (neg2 b61) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b33)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b107 : ¬ v 107 := u7x4 (d10702 v h) b35 b113 b375 b373 b114 (neg2 b199)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  exact u3x3 (d12722 v h) b18 b101 (neg2 b74)

theorem d14127 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 57 ∨ v 35 ∨ v 5 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b153 : ¬ v 153 := u4x1 (d13273 v h) b59 b57 (neg2 b199)
  exact u5x5 h.g36.c4669 b5 b35 b153 (neg2 b199) b59

theorem d14128 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b33 : v 33 := u4x0 (d14122 v h) b5 (neg2 b61) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b62 : v 62 := u3x0 (d14106 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b57 : ¬ v 57 := u7x0 (d14124 v h) b39 b34 (neg2 b33) (neg2 b62) (neg2 b61) b72
  have b59 : v 59 := u5x0 (d14127 v h) b57 b35 b5 (neg2 b199)
  have b58 : ¬ v 58 := u4x2 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b59)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d14129 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 35 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b62 : v 62 := u3x0 (d14106 v h) (neg2 b61) (neg2 b1)
  have b11 : v 11 := u4x0 (d14128 v h) b5 (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x0 h.g2.c191 (neg2 b11) (neg2 b61) (neg2 b62)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b33 : v 33 := u4x0 (d14122 v h) b5 (neg2 b61) (neg2 b1)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b33)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b81 : ¬ v 81 := u5x1 h.g16.c1894 b34 b38 b39 b72
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b375 : v 375 := u6x1 (d14125 v h) b113 b35 b5 (neg2 b61) (neg2 b1)
  have b256 : v 256 := u2x1 h.g55.c7373 (neg2 b375)
  have b15 : v 15 := u3x2 h.g46.c6560 (neg2 b276) (neg2 b256)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b40 : ¬ v 40 := u4x3 h.g1.c91 (neg2 b1) (neg2 b15) (neg2 b33)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b73 : v 73 := u5x1 h.g16.c1950 b35 b38 b39 b40
  have b255 : v 255 := u4x3 h.g33.c4120 (neg2 b256) b253 b254
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b24 : v 24 := u3x2 h.g33.c4115 (neg2 b255) (neg2 b75)
  exact u4x4 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17) (neg2 b24)

theorem d14130 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b62 : v 62 := u3x0 (d14106 v h) (neg2 b61) (neg2 b1)
  have b11 : v 11 := u4x0 (d14128 v h) b5 (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x0 h.g2.c191 (neg2 b11) (neg2 b61) (neg2 b62)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b33 : v 33 := u4x0 (d14122 v h) b5 (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b39 : v 39 := u5x0 (d14129 v h) b35 b5 (neg2 b61) (neg2 b1)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b252 : ¬ v 252 := u3x1 h.g46.c6559 (neg2 b276) b13
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  exact u5x5 h.g52.c7091 (neg2 b75) b337 b338 b339 b340

theorem d14131 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b62 : v 62 := u3x0 (d14106 v h) (neg2 b61) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b33 : v 33 := u4x0 (d14122 v h) b5 (neg2 b61) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b33)
  have b11 : v 11 := u4x0 (d14128 v h) b5 (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b9 : ¬ v 9 := u4x0 h.g2.c191 (neg2 b11) (neg2 b61) (neg2 b62)
  have b41 : ¬ v 41 := u5x1 (d14004 v h) (neg2 b11) b57 (neg2 b61) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b35 : v 35 := u4x0 (d14130 v h) b5 (neg2 b61) (neg2 b1)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b198 : v 198 := u8x0 (d11627 v h) (neg2 b35) b5 b6 (neg2 b1) b57 b105 (neg2 b33)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b37 : v 37 := u5x1 h.g16.c1915 b34 b38 b71 b72
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  exact u5x5 h.g17.c2141 b41 b45 b66 b67 b68

theorem d14134 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b5 : v 5 := u3x0 (d14131 v h) (neg2 b61) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b62 : v 62 := u3x0 (d14106 v h) (neg2 b61) (neg2 b1)
  have b4 : v 4 := u3x0 (d14052 v h) (neg2 b61) (neg2 b1)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b198 : v 198 := u5x1 (d13776 v h) (neg2 b73) b196 (neg2 b5) (neg2 b1)
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b10 : v 10 := u5x1 h.g11.c1180 b6 (neg2 b70) b14 b76
  have b57 : ¬ v 57 := u4x2 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b62)
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  exact u9x9 (d13441 v h) b57 b69 (neg2 b73) (neg2 b5) b6 (neg2 b10) b58 b11 (neg2 b1)

theorem d14135 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b3 : v 3 := u3x0 (d13982 v h) (neg2 b61) (neg2 b1)
  have b62 : v 62 := u3x0 (d14106 v h) (neg2 b61) (neg2 b1)
  have b5 : v 5 := u3x0 (d14131 v h) (neg2 b61) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b11 : v 11 := u3x0 (d14134 v h) (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b9 : ¬ v 9 := u4x0 h.g2.c191 (neg2 b11) (neg2 b61) (neg2 b62)
  have b58 : v 58 := u5x2 (d13392 v h) (neg2 b62) (neg2 b5) (neg2 b11) (neg2 b1)
  have b59 : ¬ v 59 := u4x2 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b62)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b47 : ¬ v 47 := u6x2 (d13993 v h) b59 (neg2 b5) b57 (neg2 b61) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b63 : ¬ v 63 := u4x3 h.g2.c194 (neg2 b11) (neg2 b13) (neg2 b62)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b194 : v 194 := u5x3 h.g43.c5849 b14 b122 b47 b63
  have b55 : v 55 := u5x3 h.g43.c5855 b14 b122 b47 b63
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b54 : ¬ v 54 := u4x2 h.g2.c166 (neg2 b11) (neg2 b13) (neg2 b55)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : v 230 := u5x4 h.g41.c5528 b12 b122 b46 b54
  exact u3x3 h.g46.c6555 (neg2 b276) (neg2 b230) b2

theorem d14136 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 5 ∨ v 355 ∨ ¬ v 13 ∨ v 327 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b63 : ¬ v 63 := u4x3 h.g2.c194 (neg2 b11) (neg2 b13) (neg2 b62)
  have b59 : ¬ v 59 := u4x2 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b62)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b96 : ¬ v 96 := u5x4 h.g20.c2798 b57 b61 b66 b63
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d14137 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 57 ∨ v 62 ∨ ¬ v 5 ∨ v 355 ∨ v 6 ∨ v 12 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b54 : v 54 := u5x3 h.g41.c5530 b12 b122 b46 b62
  have b198 : ¬ v 198 := u3x0 h.g29.c3754 (neg2 b96) b59
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b73 : ¬ v 73 := u5x0 (d13776 v h) b198 b196 (neg2 b5) (neg2 b1)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b17 : v 17 := u4x3 (d8019 v h) b41 b57 b49
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  exact u7x7 (d11410 v h) b6 (neg2 b70) b198 b19 b195 (neg2 b199) b105

theorem d14138 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 96 ∨ v 63 ∨ v 326 ∨ v 93 ∨ v 180 ∨ v 14 ∨ v 307 ∨ v 176 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b216 : ¬ v 216 := u3x1 h.g50.c6990 (neg2 b328) b63
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b144 : v 144 := u4x0 h.g42.c5747 b180 b216 b252
  exact u3x3 h.g48.c6800 (neg2 b305) (neg2 b144) b14

theorem d14139 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 5 ∨ ¬ v 13 ∨ v 6 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b62 : ¬ v 62 := u7x0 (d14136 v h) (neg2 b5) b355 (neg2 b13) b327 (neg2 b11) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b59 : v 59 := u9x0 (d14137 v h) b57 b62 (neg2 b5) b355 b6 b12 (neg2 b11) (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  have b58 : v 58 := u5x0 h.g21.c2896 b61 b62 b63 b72
  have b96 : ¬ v 96 := u5x4 h.g20.c2798 b57 b61 b66 b63
  have b64 : v 64 := u5x4 h.g20.c2799 b57 b61 b66 b63
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b376 : ¬ v 376 := u2x0 h.g55.c7382 b148
  have b95 : v 95 := u10x0 (d14138 v h) b96 b63 b326 b93 b180 b14 b307 b176 (neg2 b70)
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b216 : v 216 := u2x1 h.g53.c7216 (neg2 b356)
  have b189 : ¬ v 189 := u3x1 h.g53.c7217 (neg2 b356) b57
  have b47 : v 47 := u5x2 h.g43.c5852 b14 b122 (neg2 b216) b63
  have b41 : ¬ v 41 := u4x2 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b47)
  have b230 : v 230 := u6x2 (d14010 v h) (neg2 b5) (neg2 b47) (neg2 b13) (neg2 b3) (neg2 b1)
  have b43 : ¬ v 43 := u4x2 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b47)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b34 : v 34 := u5x1 h.g35.c4430 b2 (neg2 b158) b189 (neg2 b230)
  have b225 : ¬ v 225 := u4x2 (d8512 v h) b41 b43 (neg2 b199)
  have b42 : v 42 := u8x2 (d9093 v h) (neg2 b230) b43 b376 b348 b320 b85 (neg2 b199)
  have b40 : ¬ v 40 := u4x1 h.g8.c685 (neg2 b34) (neg2 b58) (neg2 b64)
  have b48 : v 48 := u5x2 h.g44.c6145 b15 b40 b189 b225
  exact u4x4 h.g8.c741 (neg2 b42) (neg2 b48) (neg2 b58) (neg2 b64)

theorem d14140 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ v 6 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b62 : ¬ v 62 := u7x0 (d14136 v h) (neg2 b5) b355 (neg2 b13) b327 (neg2 b11) (neg2 b1)
  have b57 : v 57 := u7x0 (d14139 v h) (neg2 b5) (neg2 b13) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b47 : ¬ v 47 := u6x1 (d14041 v h) (neg2 b5) (neg2 b13) (neg2 b57) (neg2 b3) (neg2 b1)
  have b46 : ¬ v 46 := u6x1 (d13657 v h) (neg2 b5) (neg2 b3) (neg2 b11) (neg2 b57) (neg2 b1)
  have b55 : v 55 := u5x3 h.g43.c5855 b14 b122 b47 b63
  have b54 : v 54 := u5x3 h.g41.c5530 b12 b122 b46 b62
  exact u4x4 h.g2.c166 (neg2 b11) (neg2 b13) (neg2 b54) (neg2 b55)

theorem d14141 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 58 ∨ ¬ v 57 ∨ v 5 ∨ v 14 ∨ ¬ v 13 ∨ v 163 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b194 : v 194 := u5x3 h.g43.c5849 b14 b122 b47 b63
  have b55 : v 55 := u5x3 h.g43.c5855 b14 b122 b47 b63
  have b216 : ¬ v 216 := u5x3 h.g43.c5852 b14 b122 b47 b63
  have b18 : v 18 := u3x2 h.g45.c6481 (neg2 b267) (neg2 b194)
  have b49 : ¬ v 49 := u4x2 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b55)
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b225 : ¬ v 225 := u4x0 (d8000 v h) b49 b163 b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b235 : v 235 := u4x1 (d7999 v h) b49 b17 b163
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  exact u3x3 h.g51.c7086 (neg2 b340) (neg2 b235) b19

theorem d14142 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 5 ∨ v 14 ∨ ¬ v 13 ∨ v 6 ∨ v 12 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b58 : v 58 := u5x0 h.g21.c2890 b61 b62 b71 b72
  have b47 : v 47 := u8x0 (d14141 v h) (neg2 b58) (neg2 b57) b5 b14 (neg2 b13) b163 (neg2 b1)
  have b46 : ¬ v 46 := u4x2 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b47)
  have b194 : v 194 := u5x3 h.g41.c5524 b12 b122 b46 b62
  have b54 : v 54 := u5x3 h.g41.c5530 b12 b122 b46 b62
  have b18 : v 18 := u3x2 h.g45.c6481 (neg2 b267) (neg2 b194)
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b225 : ¬ v 225 := u4x0 (d8000 v h) b49 b163 b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b68 : v 68 := u7x1 (d13726 v h) (neg2 b34) (neg2 b18) b67 (neg2 b58) (neg2 b57) b66
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  exact u7x7 (d11410 v h) b6 (neg2 b70) b198 b19 b195 (neg2 b199) b105

theorem d14143 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 6 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b5 : ¬ v 5 := u6x0 (d14140 v h) (neg2 b13) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b57 : ¬ v 57 := u8x0 (d14142 v h) b5 b14 (neg2 b13) b6 b12 (neg2 b11) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b353 : ¬ v 353 := u2x0 h.g53.c7191 b252
  have b351 : v 351 := u4x1 h.g53.c7199 (neg2 b91) b352 b353
  have b144 : v 144 := u2x1 h.g53.c7175 (neg2 b351)
  have b49 : v 49 := u2x1 (d8079 v h) (neg2 b351)
  have b305 : ¬ v 305 := u3x0 h.g48.c6800 (neg2 b144) b14
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b246 : ¬ v 246 := u3x0 h.g32.c4061 (neg2 b91) b54
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d14144 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 5 ∨ v 13 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b74 : v 74 := u4x0 (d7878 v h) b13 b5 (neg2 b68)
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b251 : ¬ v 251 := u3x0 h.g32.c4088 (neg2 b68) b13
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  have b86 : ¬ v 86 := u7x1 (d13180 v h) (neg2 b68) b13 b251 (neg2 b74) b249 b2
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : ¬ v 156 := u5x1 (d13902 v h) b50 b198 b195 (neg2 b1)
  exact u5x5 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158) b155

theorem d14145 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 6 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : ¬ v 13 := u5x0 (d14143 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b68 : ¬ v 68 := u5x0 (d14144 v h) b5 b13 b6 (neg2 b1)
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b58 : v 58 := u5x0 h.g21.c2890 b61 b62 b71 b72
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b18 : v 18 := u5x0 (d13890 v h) b155 b5 b13 (neg2 b1)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b34 : ¬ v 34 := u7x0 (d13726 v h) b68 (neg2 b18) b67 (neg2 b58) (neg2 b57) b66
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b49 : v 49 := u4x1 (d8000 v h) (neg2 b225) b163 b17
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : v 46 := u5x2 h.g41.c5530 b12 b122 b54 b62
  have b22 : v 22 := u5x0 h.g42.c5593 b127 b163 b54 b62
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g5.c443 (neg2 b21) (neg2 b22) (neg2 b46)
  exact u5x5 h.g17.c2141 b41 b45 b66 b67 b68

theorem d14146 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 18 ∨ v 67 ∨ v 68 ∨ v 49 ∨ ¬ v 57 ∨ v 163 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b34 : ¬ v 34 := u7x0 (d13726 v h) b68 (neg2 b18) b67 (neg2 b58) (neg2 b57) b66
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b225 : ¬ v 225 := u4x0 (d8000 v h) b49 b163 b17
  exact u5x5 h.g34.c4429 b2 b34 (neg2 b158) b189 b225

theorem d14147 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 336 ∨ v 62 ∨ ¬ v 57 ∨ v 333 ∨ v 335 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b63 : v 63 := u5x3 h.g21.c2896 b58 b61 b62 b72
  have b71 : v 71 := u5x3 h.g21.c2890 b58 b61 b62 b72
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b334 : v 334 := u5x2 h.g51.c7058 (neg2 b71) b333 b335 b336
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  exact u2x2 h.g51.c7034 (neg2 b334) b180

theorem d14148 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 68 ∨ v 49 ∨ ¬ v 194 ∨ ¬ v 43 ∨ v 46 ∨ v 275 ∨ v 62 ∨ ¬ v 57 ∨ ¬ v 5 ∨ v 13 ∨ v 163 ∨ v 335 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b333 : ¬ v 333 := u2x0 h.g51.c7026 b144
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b45 : v 45 := u5x1 h.g17.c2159 b41 b46 b67 b68
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b252 : ¬ v 252 := u3x1 h.g46.c6559 (neg2 b276) b13
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  have b58 : v 58 := u8x0 (d14147 v h) b336 b62 (neg2 b57) b333 b335 (neg2 b3) (neg2 b1)
  have b18 : ¬ v 18 := u8x1 (d14146 v h) (neg2 b58) b67 b68 b49 (neg2 b57) b163 b2
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b339 : ¬ v 339 := u3x0 h.g51.c7077 (neg2 b194) b18
  exact u5x5 h.g52.c7091 (neg2 b75) b337 b338 b339 b340

theorem d14149 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 54 ∨ ¬ v 43 ∨ ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b53 : ¬ v 53 := u4x2 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b54)
  exact u5x5 h.g40.c5205 b10 b122 b45 b53 b61

theorem d14150 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 6 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u5x0 (d14145 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b13 : ¬ v 13 := u5x0 (d14143 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b275 : ¬ v 275 := u5x0 (d14049 v h) (neg2 b11) (neg2 b57) (neg2 b3) (neg2 b1)
  have b46 : ¬ v 46 := u6x1 (d13657 v h) (neg2 b5) (neg2 b3) (neg2 b11) (neg2 b57) (neg2 b1)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b194 : v 194 := u5x3 h.g41.c5524 b12 b122 b46 b62
  have b54 : v 54 := u5x3 h.g41.c5530 b12 b122 b46 b62
  have b359 : ¬ v 359 := u3x0 h.g53.c7243 (neg2 b194) b2
  have b331 : ¬ v 331 := u3x0 h.g51.c7011 (neg2 b194) b2
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b9 : ¬ v 9 := u7x0 (d14149 v h) (neg2 b54) (neg2 b43) (neg2 b5) (neg2 b11) (neg2 b3) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b360 : ¬ v 360 := u4x1 (d13940 v h) b9 b275 b274
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b332 : ¬ v 332 := u3x0 h.g51.c7022 (neg2 b244) b9
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b68 : v 68 := u15x1 (d14148 v h) b67 b49 (neg2 b194) (neg2 b43) b46 b275 b62 (neg2 b57) (neg2 b5) b13 b163 b335 (neg2 b3) (neg2 b1)
  have b14 : v 14 := u4x0 (d13914 v h) (neg2 b68) b13 b2
  have b357 : v 357 := u5x1 h.g53.c7257 (neg2 b68) b358 b359 b360
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b148 : v 148 := u2x1 h.g53.c7225 (neg2 b357)
  have b64 : v 64 := u5x4 h.g21.c2979 b59 b61 b62 b63
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  exact u4x4 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57) (neg2 b64)

theorem d14151 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 94 ∨ v 76 ∨ ¬ v 198 ∨ v 62 ∨ v 93 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b95 : ¬ v 95 := u5x3 h.g21.c2974 b59 b61 b62 b76
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d14152 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ ¬ v 59 ∨ v 94 ∨ ¬ v 194 ∨ v 235 ∨ v 246 ∨ v 339 ∨ v 323 ∨ v 57 ∨ ¬ v 5 ∨ v 13 ∨ v 6 ∨ v 176 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : ¬ v 96 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b68 : v 68 := u5x4 h.g20.c2794 b57 b61 b66 (neg2 b95)
  have b64 : v 64 := u5x4 h.g20.c2796 b57 b61 b66 (neg2 b95)
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b338 : v 338 := u5x2 h.g52.c7091 (neg2 b75) b337 b339 b340
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b127 : ¬ v 127 := u3x1 h.g48.c6797 (neg2 b305) b6
  have b191 : ¬ v 191 := u2x0 h.g28.c3698 b90
  have b18 : v 18 := u3x2 h.g51.c7069 (neg2 b338) (neg2 b158)
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b192 : v 192 := u5x3 h.g28.c3722 (neg2 b194) b190 b191 b193
  have b91 : ¬ v 91 := u11x3 (d13223 v h) (neg2 b58) (neg2 b18) b235 b127 b357 (neg2 b64) (neg2 b68) b13 b163 b2
  exact u2x2 h.g28.c3706 (neg2 b192) b91

theorem d14153 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 54 ∨ v 62 ∨ v 6 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : ¬ v 57 := u5x0 (d14150 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b5 : v 5 := u5x0 (d14145 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b17 : v 17 := u4x3 (d8001 v h) b49 b57 b163
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b51 : ¬ v 51 := u4x2 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b54)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b234 : ¬ v 234 := u3x0 h.g31.c3986 (neg2 b92) b51
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b13 : ¬ v 13 := u5x0 (d14143 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b194 : v 194 := u5x3 h.g41.c5524 b12 b122 b46 b62
  have b212 : ¬ v 212 := u5x3 h.g41.c5527 b12 b122 b46 b62
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b331 : ¬ v 331 := u3x0 h.g51.c7011 (neg2 b194) b2
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b59 : v 59 := u7x0 (d14151 v h) b94 b76 (neg2 b198) b62 b93 b61
  have b96 : v 96 := u14x0 (d14152 v h) (neg2 b59) b94 (neg2 b194) b235 b246 b339 b323 b57 (neg2 b5) b13 b6 b176 (neg2 b1)
  have b67 : v 67 := u5x3 h.g20.c2792 b57 b61 b66 (neg2 b96)
  have b332 : v 332 := u5x4 h.g51.c7025 (neg2 b67) b329 b330 b331
  have b252 : v 252 := u2x1 h.g51.c7017 (neg2 b332)
  have b230 : ¬ v 230 := u3x1 h.g51.c7019 (neg2 b332) b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6559 (neg2 b252) b13
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b9 : ¬ v 9 := u7x0 (d14149 v h) (neg2 b54) (neg2 b43) (neg2 b5) (neg2 b11) (neg2 b3) (neg2 b1)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  exact u2x2 (d8050 v h) (neg2 b136) b9

theorem d14154 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 62 ∨ v 6 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u5x0 (d14145 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b13 : ¬ v 13 := u5x0 (d14143 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b46 : v 46 := u7x0 (d14153 v h) (neg2 b54) b62 b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b42 : v 42 := u8x2 (d9093 v h) (neg2 b230) b43 b376 b348 b320 b85 (neg2 b199)
  have b50 : v 50 := u4x0 (d9959 v h) (neg2 b230) b49 (neg2 b158)
  exact u4x4 h.g8.c711 (neg2 b42) (neg2 b46) (neg2 b50) (neg2 b54)

theorem d14155 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 42 ∨ ¬ v 230 ∨ ¬ v 46 ∨ ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b38)
  have b34 : ¬ v 34 := u4x0 h.g7.c627 (neg2 b38) (neg2 b42) (neg2 b46)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  exact u9x9 (d10509 v h) (neg2 b230) b346 b374 b290 b82 b345 b373 b289 b34

theorem d14156 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 6 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : ¬ v 57 := u5x0 (d14150 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : v 5 := u5x0 (d14145 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b13 : ¬ v 13 := u5x0 (d14143 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b54 : ¬ v 54 := u6x0 (d14154 v h) b62 b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b46 : v 46 := u5x2 h.g41.c5530 b12 b122 b54 b62
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b42 : v 42 := u8x2 (d9093 v h) (neg2 b230) b43 b376 b348 b320 b85 (neg2 b199)
  have b38 : ¬ v 38 := u7x0 (d14155 v h) (neg2 b42) (neg2 b230) (neg2 b46) (neg2 b5) (neg2 b11) (neg2 b1)
  have b22 : v 22 := u5x0 h.g42.c5647 b38 b163 b54 b62
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  have b18 : ¬ v 18 := u4x0 h.g5.c431 (neg2 b22) (neg2 b42) (neg2 b46)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  exact u15x15 (d9130 v h) (neg2 b230) b283 b367 b311 b339 b310 b282 b338 b366 b365 b337 b309 b281 b18 b51

theorem d14157 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 230 ∨ ¬ v 62 ∨ ¬ v 5 ∨ v 337 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u5x2 (d13392 v h) (neg2 b62) (neg2 b5) (neg2 b11) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b18 : ¬ v 18 := u4x0 h.g5.c487 (neg2 b22) (neg2 b58) (neg2 b62)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b340 : ¬ v 340 := u3x0 h.g51.c7085 (neg2 b230) b18
  exact u5x5 h.g52.c7091 (neg2 b75) b337 b338 b339 b340

theorem d14158 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 6 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u5x0 (d14145 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b62 : v 62 := u5x0 (d14156 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b59 : ¬ v 59 := u4x2 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b62)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b233 : ¬ v 233 := u5x0 (d13774 v h) b106 (neg2 b5) b59 (neg2 b1)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b57 : ¬ v 57 := u5x0 (d14150 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b13 : ¬ v 13 := u5x0 (d14143 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b230 : v 230 := u5x4 h.g41.c5528 b12 b122 b46 b54
  have b248 : ¬ v 248 := u5x4 h.g41.c5529 b12 b122 b46 b54
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b322 : ¬ v 322 := u2x0 h.g50.c6934 b248
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b127 : ¬ v 127 := u3x1 h.g48.c6797 (neg2 b305) b6
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b22 : ¬ v 22 := u7x0 (d14157 v h) (neg2 b230) (neg2 b62) (neg2 b5) b337 (neg2 b11) (neg2 b1)
  have b235 : v 235 := u5x4 h.g42.c5591 b22 b127 b163 b54
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b234 : v 234 := u4x3 (d12728 v h) (neg2 b235) b231 b233
  have b321 : ¬ v 321 := u2x0 h.g50.c6926 b212
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b67 : v 67 := u5x3 h.g20.c2792 b57 b61 b66 (neg2 b96)
  have b383 : v 383 := u4x2 h.g56.c7456 (neg2 b96) b382 b384
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b184 : v 184 := u2x1 h.g56.c7440 (neg2 b383)
  have b183 : v 183 := u4x3 h.g28.c3656 (neg2 b184) b181 b182
  have b16 : v 16 := u3x1 (d12731 v h) (neg2 b184) b261
  have b15 : v 15 := u3x2 h.g27.c3649 (neg2 b183) (neg2 b67)
  exact u4x4 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3) (neg2 b16)

theorem d14159 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b5 : v 5 := u5x0 (d14145 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b57 : ¬ v 57 := u5x0 (d14150 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b62 : v 62 := u5x0 (d14156 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b58 : v 58 := u5x2 (d13392 v h) (neg2 b62) (neg2 b5) (neg2 b11) (neg2 b1)
  have b59 : ¬ v 59 := u4x2 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b62)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b54 : v 54 := u5x0 (d14158 v h) b6 (neg2 b11) (neg2 b3) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b50 : ¬ v 50 := u4x0 h.g9.c767 (neg2 b54) (neg2 b58) (neg2 b62)
  have b9 : ¬ v 9 := u7x0 (d14149 v h) (neg2 b54) (neg2 b43) (neg2 b5) (neg2 b11) (neg2 b3) (neg2 b1)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b17 : v 17 := u4x3 (d8001 v h) b49 b57 b163
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b194 : v 194 := u6x2 (d13648 v h) (neg2 b5) b230 (neg2 b3) (neg2 b11) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b381 : v 381 := u4x3 h.g55.c7431 (neg2 b92) b379 b380
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b256 : v 256 := u2x1 h.g55.c7423 (neg2 b381)
  have b64 : v 64 := u5x4 h.g20.c2796 b57 b61 b66 (neg2 b95)
  have b15 : v 15 := u3x2 h.g46.c6560 (neg2 b276) (neg2 b256)
  exact u4x4 h.g2.c195 (neg2 b11) (neg2 b15) (neg2 b62) (neg2 b64)

theorem d14160 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ v 94 ∨ v 197 ∨ v 246 ∨ v 323 ∨ v 57 ∨ v 5 ∨ v 324 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : ¬ v 96 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b68 : v 68 := u5x4 h.g20.c2794 b57 b61 b66 (neg2 b95)
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  exact u2x2 h.g28.c3731 (neg2 b196) b90

theorem d14161 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 230 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b17 : v 17 := u4x3 (d8001 v h) b49 b57 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b96 : v 96 := u9x0 (d14160 v h) b94 b197 b246 b323 b57 b5 b324 (neg2 b1)
  have b67 : v 67 := u5x3 h.g20.c2792 b57 b61 b66 (neg2 b96)
  have b63 : v 63 := u5x3 h.g20.c2798 b57 b61 b66 (neg2 b96)
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b55 : ¬ v 55 := u4x1 h.g9.c782 (neg2 b54) (neg2 b62) (neg2 b63)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b59 : v 59 := u10x4 (d13178 v h) (neg2 b96) (neg2 b62) (neg2 b74) (neg2 b6) b57 b61 (neg2 b11) b107 (neg2 b1)
  have b43 : v 43 := u7x2 (d13198 v h) (neg2 b67) b160 b155 b196 b5 (neg2 b1)
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b47 : ¬ v 47 := u4x1 h.g8.c745 (neg2 b43) (neg2 b59) (neg2 b63)
  exact u5x5 h.g43.c5853 b14 b122 b47 b55 b230

theorem d14162 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 59 ∨ v 230 ∨ ¬ v 54 ∨ v 57 ∨ ¬ v 62 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b67 : v 67 := u5x3 h.g20.c2792 b57 b61 b66 (neg2 b96)
  have b63 : v 63 := u5x3 h.g20.c2798 b57 b61 b66 (neg2 b96)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b55 : ¬ v 55 := u4x1 h.g9.c782 (neg2 b54) (neg2 b62) (neg2 b63)
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b47 : v 47 := u5x2 h.g43.c5853 b14 b122 b55 b230
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b43 : ¬ v 43 := u4x0 h.g8.c745 (neg2 b47) (neg2 b59) (neg2 b63)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  exact u3x3 h.g29.c3753 (neg2 b198) (neg2 b88) b43

theorem d14163 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 96 ∨ v 113 ∨ ¬ v 35 ∨ ¬ v 59 ∨ v 49 ∨ ¬ v 54 ∨ v 57 ∨ ¬ v 62 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b51 : ¬ v 51 := u4x0 h.g9.c772 (neg2 b54) (neg2 b59) (neg2 b62)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b67 : v 67 := u5x3 h.g20.c2791 b57 b61 b66 b68
  have b95 : ¬ v 95 := u5x3 h.g20.c2794 b57 b61 b66 b68
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b50 : ¬ v 50 := u4x0 h.g9.c767 (neg2 b54) (neg2 b58) (neg2 b62)
  have b34 : ¬ v 34 := u4x0 h.g8.c680 (neg2 b35) (neg2 b58) (neg2 b59)
  exact u9x9 (d10912 v h) (neg2 b158) b49 b90 b50 b155 b114 b154 b34 b113

theorem d14164 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b163 : v 163 := u7x0 (d14161 v h) b230 (neg2 b54) (neg2 b62) (neg2 b11) (neg2 b3) (neg2 b1)
  have b59 : v 59 := u7x6 (d9241 v h) (neg2 b163) (neg2 b199) b382 b354 b326 b93
  have b51 : ¬ v 51 := u4x0 h.g9.c772 (neg2 b54) (neg2 b59) (neg2 b62)
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b35 : v 35 := u5x1 h.g36.c4676 b5 (neg2 b163) (neg2 b199) b225
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b96 : ¬ v 96 := u9x0 (d14162 v h) (neg2 b59) b230 (neg2 b54) b57 (neg2 b62) b5 (neg2 b6) (neg2 b1)
  have b68 : v 68 := u11x0 (d14163 v h) b96 b113 (neg2 b35) (neg2 b59) b49 (neg2 b54) b57 (neg2 b62) b5 (neg2 b1)
  have b43 : v 43 := u6x2 (d8405 v h) (neg2 b68) (neg2 b199) b51 (neg2 b163) b5
  have b46 : ¬ v 46 := u4x1 h.g8.c744 (neg2 b43) (neg2 b59) (neg2 b62)
  have b194 : v 194 := u5x3 h.g41.c5522 b12 b122 b46 b230
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b34 : v 34 := u5x1 h.g35.c4432 b2 (neg2 b158) (neg2 b194) b225
  exact u4x4 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58) (neg2 b59)

theorem d14165 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b230 : v 230 := u6x0 (d14164 v h) (neg2 b54) (neg2 b62) (neg2 b11) (neg2 b3) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b332 : ¬ v 332 := u3x0 h.g51.c7019 (neg2 b230) b2
  have b360 : ¬ v 360 := u3x0 h.g53.c7251 (neg2 b230) b2
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b13 : ¬ v 13 := u7x3 (d13934 v h) (neg2 b54) (neg2 b9) b360 b359 (neg2 b11) (neg2 b1)
  have b53 : ¬ v 53 := u4x2 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b54)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b56 : v 56 := u5x4 h.g19.c2468 b49 b53 b66 b67
  exact u4x4 h.g9.c783 (neg2 b54) (neg2 b56) (neg2 b62) (neg2 b64)

theorem d14166 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 360 ∨ ¬ v 62 ∨ v 359 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b357 : v 357 := u5x1 h.g53.c7257 (neg2 b68) b358 b359 b360
  have b15 : ¬ v 15 := u4x1 h.g2.c195 (neg2 b11) (neg2 b62) (neg2 b64)
  have b148 : v 148 := u2x1 h.g53.c7225 (neg2 b357)
  exact u2x2 (d8053 v h) (neg2 b148) b15

theorem d14167 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ ¬ v 62 ∨ v 5 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b332 : ¬ v 332 := u3x0 h.g51.c7019 (neg2 b230) b2
  have b360 : ¬ v 360 := u3x0 h.g53.c7251 (neg2 b230) b2
  have b67 : v 67 := u6x0 (d14166 v h) b360 (neg2 b62) b359 (neg2 b11) (neg2 b1)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b329 : v 329 := u5x1 h.g51.c7025 (neg2 b67) b330 b331 b332
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b144 : v 144 := u2x1 h.g50.c6993 (neg2 b329)
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b63 : v 63 := u5x3 h.g20.c2797 b57 b61 b66 b68
  exact u4x4 h.g2.c194 (neg2 b11) (neg2 b13) (neg2 b62) (neg2 b63)

theorem d14168 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 46 ∨ v 57 ∨ ¬ v 62 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b95 : ¬ v 95 := u5x3 h.g20.c2794 b57 b61 b66 b68
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b43 : v 43 := u3x2 h.g29.c3753 (neg2 b198) (neg2 b88)
  have b59 : ¬ v 59 := u4x2 h.g8.c744 (neg2 b43) (neg2 b46) (neg2 b62)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d14169 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b54 : ¬ v 54 := u5x0 (d14165 v h) (neg2 b62) (neg2 b11) (neg2 b3) (neg2 b1)
  have b230 : ¬ v 230 := u5x0 (d14167 v h) (neg2 b62) b5 (neg2 b11) (neg2 b1)
  have b46 : v 46 := u5x2 h.g41.c5528 b12 b122 b54 b230
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b67 : ¬ v 67 := u6x0 (d14168 v h) (neg2 b46) b57 (neg2 b62) b5 (neg2 b1)
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b360 : v 360 := u6x1 (d14166 v h) b67 (neg2 b62) b359 (neg2 b11) (neg2 b1)
  have b48 : ¬ v 48 := u4x1 h.g9.c755 (neg2 b46) (neg2 b62) (neg2 b64)
  have b9 : v 9 := u4x0 (d13940 v h) (neg2 b360) b275 b274
  have b45 : v 45 := u5x1 h.g17.c2143 b41 b66 b67 b48
  exact u4x4 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45) (neg2 b46)

theorem d14170 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 46 ∨ v 67 ∨ v 57 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b194 : v 194 := u5x3 h.g40.c5199 b10 b122 b45 b61
  have b48 : v 48 := u5x4 h.g17.c2143 b41 b45 b66 b67
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b42 : ¬ v 42 := u4x0 h.g8.c741 (neg2 b48) (neg2 b58) (neg2 b64)
  have b156 : ¬ v 156 := u8x4 (d13614 v h) b5 (neg2 b64) b96 (neg2 b68) (neg2 b58) b57 (neg2 b1)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  exact u2x2 h.g25.c3466 (neg2 b155) b86

theorem d14171 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 67 ∨ v 230 ∨ v 57 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b62 : ¬ v 62 := u4x0 (d14169 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b46 : v 46 := u5x2 h.g41.c5530 b12 b122 b54 b62
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b9 : ¬ v 9 := u7x0 (d14170 v h) (neg2 b46) b67 b57 (neg2 b11) (neg2 b3) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b360 : ¬ v 360 := u4x1 (d13940 v h) b9 b275 b274
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b357 : v 357 := u5x1 h.g53.c7257 (neg2 b68) b358 b359 b360
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b148 : v 148 := u2x1 h.g53.c7225 (neg2 b357)
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  have b56 : v 56 := u5x3 h.g44.c6178 b16 b122 b48 b230
  have b194 : v 194 := u5x3 h.g44.c6172 b16 b122 b48 b230
  have b49 : ¬ v 49 := u4x2 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b56)
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b18 : v 18 := u5x0 h.g35.c4459 b127 (neg2 b158) (neg2 b194) b235
  have b17 : v 17 := u4x3 (d8019 v h) b41 b57 b49
  have b59 : ¬ v 59 := u12x0 (d13613 v h) b198 b162 b127 b195 b159 b234 (neg2 b64) (neg2 b18) (neg2 b58) b231 (neg2 b1)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  exact u5x5 h.g42.c5593 b22 b127 b163 b54 b62

theorem d14172 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 323 ∨ v 247 ∨ v 198 ∨ v 245 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  exact u4x4 h.g50.c6967 (neg2 b90) b323 b324 b325

theorem d14173 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 230 ∨ v 57 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b62 : ¬ v 62 := u4x0 (d14169 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b54 : v 54 := u7x0 (d14171 v h) b67 b230 b57 (neg2 b11) (neg2 b3) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b17 : ¬ v 17 := u8x0 (d14172 v h) b323 b247 b198 b245 (neg2 b11) (neg2 b3) (neg2 b1)
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b41 : v 41 := u4x0 (d8019 v h) b57 b49 b17
  have b59 : v 59 := u7x6 (d9241 v h) (neg2 b163) (neg2 b199) b382 b354 b326 b93
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b194 : v 194 := u5x3 h.g41.c5524 b12 b122 b46 b62
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b156 : ¬ v 156 := u8x4 (d13614 v h) b5 (neg2 b64) b96 (neg2 b68) (neg2 b58) b57 (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  exact u3x3 h.g25.c3468 (neg2 b155) (neg2 b70) b4

theorem d14174 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 67 ∨ v 57 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b43 : v 43 := u3x2 h.g29.c3753 (neg2 b198) (neg2 b88)
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b17 : v 17 := u4x3 (d8019 v h) b41 b57 b49
  have b25 : v 25 := u4x0 (d8046 v h) b57 b41 b49
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b78 : ¬ v 78 := u6x0 (d11500 v h) (neg2 b17) b27 (neg2 b74) b105 (neg2 b25)
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b80 : ¬ v 80 := u3x1 h.g29.c3751 (neg2 b198) b27
  have b7 : v 7 := u4x2 (d7901 v h) b80 b78 (neg2 b67)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b73 : ¬ v 73 := u5x1 h.g13.c1466 b20 b78 (neg2 b75) b80
  have b21 : v 21 := u5x1 h.g13.c1511 b20 b22 (neg2 b75) b80
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  exact u5x5 h.g12.c1264 b8 b10 b12 b79 b80

theorem d14175 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 57 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b95 : ¬ v 95 := u5x3 h.g20.c2794 b57 b61 b66 b68
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b43 : v 43 := u3x2 h.g29.c3753 (neg2 b198) (neg2 b88)
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b49 : v 49 := u6x0 (d14174 v h) (neg2 b67) b57 (neg2 b11) (neg2 b3) (neg2 b1)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b17 : ¬ v 17 := u4x0 h.g5.c449 (neg2 b18) (neg2 b49) (neg2 b50)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b189 : ¬ v 189 := u5x3 h.g33.c4226 b17 b127 b41 b57
  have b55 : v 55 := u5x3 h.g19.c2599 b51 b73 b54 (neg2 b92)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b39 : ¬ v 39 := u4x1 h.g7.c656 (neg2 b34) (neg2 b50) (neg2 b55)
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b33 : ¬ v 33 := u4x0 h.g7.c645 (neg2 b34) (neg2 b49) (neg2 b50)
  exact u5x5 h.g15.c1822 b33 b37 b66 b39 b68

theorem d14176 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b62 : ¬ v 62 := u4x0 (d14169 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b67 : ¬ v 67 := u5x0 (d14175 v h) b57 (neg2 b11) (neg2 b3) (neg2 b1)
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b230 : v 230 := u6x1 (d14173 v h) b67 b57 (neg2 b11) (neg2 b3) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b360 : ¬ v 360 := u3x0 h.g53.c7251 (neg2 b230) b2
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b357 : v 357 := u5x1 h.g53.c7257 (neg2 b68) b358 b359 b360
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b148 : v 148 := u2x1 h.g53.c7225 (neg2 b357)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b46 : ¬ v 46 := u7x1 (d14170 v h) (neg2 b9) b67 b57 (neg2 b11) (neg2 b3) (neg2 b1)
  have b54 : v 54 := u5x3 h.g41.c5530 b12 b122 b46 b62
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g2.c167 (neg2 b11) (neg2 b15) (neg2 b54)
  exact u5x5 h.g19.c2468 b49 b53 b66 b67 b56

theorem d14177 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 227 ∨ ¬ v 230 ∨ v 59 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b228 : v 228 := u5x3 h.g31.c3954 (neg2 b230) b226 b227 b229
  have b95 : ¬ v 95 := u6x0 (d13605 v h) b198 b195 b105 b59 (neg2 b1)
  exact u2x2 h.g31.c3938 (neg2 b228) b95

theorem d14178 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 67 ∨ v 49 ∨ v 59 ∨ v 62 ∨ v 5 ∨ v 12 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b326 : ¬ v 326 := u3x0 h.g50.c6973 (neg2 b136) b61
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b68 : ¬ v 68 := u6x0 (d14177 v h) b227 (neg2 b230) b59 b5 (neg2 b1)
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b54 : ¬ v 54 := u4x3 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b53)
  have b46 : v 46 := u5x2 h.g41.c5530 b12 b122 b54 b62
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  exact u5x5 h.g17.c2141 b41 b45 b66 b67 b68

theorem d14179 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 94 ∨ v 68 ∨ v 67 ∨ v 49 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b57 : v 57 := u4x0 (d14176 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b62 : ¬ v 62 := u4x0 (d14169 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b46 : v 46 := u5x2 h.g41.c5530 b12 b122 b54 b62
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b9 : ¬ v 9 := u4x0 h.g1.c135 (neg2 b11) (neg2 b45) (neg2 b46)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b17 : v 17 := u4x0 (d8017 v h) b235 b41 b49
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b163 : v 163 := u5x2 h.g42.c5593 b22 b127 b54 b62
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b35 : v 35 := u5x1 h.g36.c4678 b5 (neg2 b163) (neg2 b199) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b76 : ¬ v 76 := u8x7 (d11785 v h) b22 b173 b209 b137 b138 (neg2 b75) b245
  have b63 : v 63 := u5x3 h.g21.c2977 b59 b61 b62 b76
  have b198 : ¬ v 198 := u7x3 (d14151 v h) b59 b94 b76 b62 b93 b61
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b74 : v 74 := u4x1 (d7877 v h) b76 b13 b5
  exact u3x3 h.g28.c3734 (neg2 b196) (neg2 b74) b19

theorem d14180 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 53 ∨ v 68 ∨ v 67 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b45 : ¬ v 45 := u4x0 h.g8.c723 (neg2 b46) (neg2 b53) (neg2 b54)
  exact u5x5 h.g17.c2141 b41 b45 b66 b67 b68

theorem d14181 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ v 298 ∨ v 94 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b57 : v 57 := u4x0 (d14176 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b62 : ¬ v 62 := u4x0 (d14169 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b95 : ¬ v 95 := u5x3 h.g21.c2893 b58 b61 b62 b72
  have b71 : v 71 := u5x3 h.g21.c2890 b58 b61 b62 b72
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d14182 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 68 ∨ v 67 ∨ v 49 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b57 : v 57 := u4x0 (d14176 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b62 : ¬ v 62 := u4x0 (d14169 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b54 : v 54 := u8x0 (d14179 v h) b94 b68 b67 b49 (neg2 b11) (neg2 b3) (neg2 b1)
  have b9 : ¬ v 9 := u4x0 h.g2.c163 (neg2 b11) (neg2 b53) (neg2 b54)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b46 : ¬ v 46 := u7x0 (d14180 v h) (neg2 b54) (neg2 b53) b68 b67 (neg2 b11) (neg2 b1)
  have b194 : v 194 := u5x3 h.g41.c5524 b12 b122 b46 b62
  have b18 : v 18 := u5x0 h.g35.c4459 b127 (neg2 b158) (neg2 b194) b235
  have b17 : ¬ v 17 := u7x0 (d14181 v h) (neg2 b18) b298 b94 (neg2 b11) (neg2 b3) (neg2 b1)
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b35 : v 35 := u5x1 h.g36.c4678 b5 (neg2 b163) (neg2 b199) b59
  have b50 : ¬ v 50 := u4x2 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b53)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b225 : ¬ v 225 := u4x1 (d10029 v h) b50 b49 b2
  have b34 : v 34 := u5x1 h.g35.c4435 b2 (neg2 b158) b50 b225
  exact u7x7 (d8403 v h) b68 b33 b66 (neg2 b34) (neg2 b18) b17 b67

theorem d14183 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 68 ∨ v 67 ∨ v 49 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b57 : v 57 := u4x0 (d14176 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b94 : v 94 := u7x0 (d14182 v h) b68 b67 b49 (neg2 b11) (neg2 b3) (neg2 b1)
  have b326 : v 326 := u4x1 h.g50.c6992 (neg2 b94) b327 b328
  have b136 : ¬ v 136 := u3x1 h.g50.c6973 (neg2 b326) b61
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b62 : ¬ v 62 := u4x0 (d14169 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b153 : ¬ v 153 := u5x2 h.g33.c4218 b17 b127 b49 b235
  have b35 : v 35 := u5x1 h.g36.c4678 b5 (neg2 b163) (neg2 b199) b59
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b194 : v 194 := u5x3 h.g41.c5524 b12 b122 b46 b62
  have b18 : v 18 := u8x0 (d10651 v h) b59 (neg2 b57) b155 b73 b43 (neg2 b41) b2
  have b34 : ¬ v 34 := u7x3 (d8403 v h) b68 b33 b66 (neg2 b18) b17 b67
  exact u5x5 (d10235 v h) (neg2 b194) b33 b34 b153 b2

theorem d14184 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 67 ∨ v 49 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b62 : ¬ v 62 := u4x0 (d14169 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b57 : v 57 := u4x0 (d14176 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b230 : ¬ v 230 := u9x0 (d14178 v h) b67 b49 b59 b62 b5 b12 (neg2 b11) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b94 : v 94 := u7x0 (d14182 v h) b68 b67 b49 (neg2 b11) (neg2 b3) (neg2 b1)
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b326 : v 326 := u4x1 h.g50.c6992 (neg2 b94) b327 b328
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b136 : ¬ v 136 := u3x1 h.g50.c6973 (neg2 b326) b61
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b17 : v 17 := u7x0 (d14183 v h) b68 b67 b49 (neg2 b11) (neg2 b3) (neg2 b1)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b13 : v 13 := u5x3 (d13890 v h) b18 b155 b5 (neg2 b1)
  have b194 : ¬ v 194 := u5x3 h.g35.c4459 b18 b127 (neg2 b158) b235
  exact u6x6 (d14039 v h) (neg2 b11) b194 b230 (neg2 b13) (neg2 b3) (neg2 b1)

theorem d14185 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 68 ∨ v 230 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b57 : v 57 := u4x0 (d14176 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b95 : ¬ v 95 := u6x0 (d13605 v h) b198 b195 b105 b59 (neg2 b1)
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b62 : ¬ v 62 := u4x0 (d14169 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b74 : ¬ v 74 := u3x1 h.g28.c3734 (neg2 b196) b19
  have b13 : v 13 := u4x1 (d7878 v h) b74 b5 (neg2 b68)
  have b194 : v 194 := u6x1 (d14039 v h) (neg2 b11) b230 (neg2 b13) (neg2 b3) (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b18 : v 18 := u5x0 h.g35.c4459 b127 (neg2 b158) (neg2 b194) b235
  have b58 : v 58 := u5x0 h.g21.c2896 b61 b62 b63 b72
  exact u4x4 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57) (neg2 b58)

theorem d14186 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 49 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b57 : v 57 := u4x0 (d14176 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b62 : ¬ v 62 := u4x0 (d14169 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b230 : ¬ v 230 := u9x0 (d14178 v h) b67 b49 b59 b62 b5 b12 (neg2 b11) (neg2 b1)
  have b68 : v 68 := u6x0 (d14184 v h) b67 b49 (neg2 b11) (neg2 b3) (neg2 b1)
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b95 : ¬ v 95 := u6x0 (d13605 v h) b198 b195 b105 b59 (neg2 b1)
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b17 : ¬ v 17 := u6x0 (d14185 v h) (neg2 b68) b230 (neg2 b11) (neg2 b3) (neg2 b1)
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b153 : ¬ v 153 := u5x2 h.g33.c4218 b17 b127 b49 b235
  have b35 : v 35 := u5x1 h.g36.c4678 b5 (neg2 b163) (neg2 b199) b59
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b194 : v 194 := u5x3 h.g41.c5524 b12 b122 b46 b62
  have b51 : v 51 := u6x3 (d8405 v h) (neg2 b68) (neg2 b199) b43 (neg2 b163) b5
  have b34 : v 34 := u5x2 (d10235 v h) (neg2 b194) b33 b153 b2
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b50 : ¬ v 50 := u4x2 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b51)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u5x1 (d13902 v h) b50 b198 b195 (neg2 b1)
  exact u5x5 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158) b155

theorem d14187 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b57 : v 57 := u4x0 (d14176 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b62 : ¬ v 62 := u4x0 (d14169 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b67 : v 67 := u5x0 (d14186 v h) b49 (neg2 b11) (neg2 b3) (neg2 b1)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b198 : v 198 := u5x3 (d13177 v h) b5 b196 (neg2 b67) (neg2 b199)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b43 : v 43 := u3x2 h.g29.c3753 (neg2 b198) (neg2 b88)
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b17 : v 17 := u4x0 (d8017 v h) b235 b41 b49
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b298 : v 298 := u7x2 (d14181 v h) (neg2 b17) (neg2 b18) b94 (neg2 b11) (neg2 b3) (neg2 b1)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b136 : v 136 := u2x1 h.g48.c6736 (neg2 b298)
  have b140 : ¬ v 140 := u3x1 h.g48.c6741 (neg2 b298) b62
  have b63 : v 63 := u5x3 h.g21.c2896 b58 b61 b62 b72
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b337 : ¬ v 337 := u3x0 h.g51.c7064 (neg2 b136) b21
  have b248 : v 248 := u2x1 h.g49.c6851 (neg2 b312)
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b340 : ¬ v 340 := u3x0 h.g51.c7089 (neg2 b248) b22
  exact u5x5 h.g52.c7091 (neg2 b75) b337 b338 b339 b340

theorem d14188 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 17 ∨ ¬ v 49 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b198 : v 198 := u5x3 (d13177 v h) b5 b196 (neg2 b67) (neg2 b199)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  exact u3x3 h.g26.c3488 (neg2 b157) (neg2 b92) b50

theorem d14189 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 163 ∨ v 19 ∨ v 51 ∨ v 59 ∨ ¬ v 57 ∨ v 62 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3521 (neg2 b92) b51
  have b63 : v 63 := u5x3 h.g21.c2977 b59 b61 b62 b76
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b74 : ¬ v 74 := u3x1 h.g26.c3502 (neg2 b160) b19
  exact u4x4 (d7877 v h) b76 b74 b13 b5

theorem d14190 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b49 : v 49 := u4x0 (d14187 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b57 : v 57 := u4x0 (d14176 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b62 : ¬ v 62 := u4x0 (d14169 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b163 : v 163 := u5x2 h.g42.c5593 b22 b127 b54 b62
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b198 : ¬ v 198 := u9x0 (d14189 v h) (neg2 b163) b19 b51 b59 (neg2 b57) b62 b5 (neg2 b1)
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b58 : ¬ v 58 := u4x3 h.g9.c757 (neg2 b49) (neg2 b50) (neg2 b57)
  have b4 : ¬ v 4 := u4x1 h.g3.c309 (neg2 b3) (neg2 b49) (neg2 b50)
  have b18 : ¬ v 18 := u4x1 h.g5.c449 (neg2 b17) (neg2 b49) (neg2 b50)
  have b63 : v 63 := u5x3 h.g21.c2896 b58 b61 b62 b72
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  exact u5x5 (d13890 v h) b18 b155 b5 b13 (neg2 b1)

theorem d14191 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 198 ∨ v 73 ∨ v 51 ∨ ¬ v 49 ∨ ¬ v 57 ∨ v 62 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b74 : ¬ v 74 := u3x1 h.g28.c3734 (neg2 b196) b19
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b58 : ¬ v 58 := u4x3 h.g9.c757 (neg2 b49) (neg2 b50) (neg2 b57)
  have b63 : v 63 := u5x3 h.g21.c2896 b58 b61 b62 b72
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b55 : ¬ v 55 := u4x1 h.g9.c762 (neg2 b49) (neg2 b57) (neg2 b63)
  have b15 : v 15 := u4x3 (d7879 v h) b74 b13 b5
  have b56 : v 56 := u5x4 h.g19.c2582 b51 b73 b74 b55
  exact u4x4 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49) (neg2 b56)

theorem d14192 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 67 ∨ ¬ v 19 ∨ v 17 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  exact u7x7 (d13130 v h) (neg2 b19) b68 (neg2 b21) b67 (neg2 b6) b5 b66

theorem d14193 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 68 ∨ ¬ v 19 ∨ v 73 ∨ v 5 ∨ ¬ v 6 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b14 : v 14 := u4x0 (d13914 v h) (neg2 b68) b13 b2
  have b74 : v 74 := u5x2 h.g9.c874 b5 b73 b13 (neg2 b68)
  have b23 : ¬ v 23 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b19)
  exact u4x4 (d13174 v h) (neg2 b68) b23 b13 (neg2 b74)

theorem d14194 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b62 : ¬ v 62 := u4x0 (d14169 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b49 : v 49 := u4x0 (d14187 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : v 46 := u5x2 h.g41.c5530 b12 b122 b54 b62
  have b57 : v 57 := u4x0 (d14176 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b47 : ¬ v 47 := u4x3 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46)
  exact u5x5 h.g43.c5855 b14 b122 b47 b55 b63

theorem d14195 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 13 ∨ v 17 ∨ v 59 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b68 : ¬ v 68 := u7x1 (d14193 v h) b13 (neg2 b19) b73 b5 (neg2 b6) b2
  have b67 : v 67 := u7x1 (d14192 v h) b68 (neg2 b19) b17 b5 (neg2 b6) (neg2 b1)
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b198 : v 198 := u6x3 (d12982 v h) b5 (neg2 b19) (neg2 b1) b105 (neg2 b67)
  have b332 : v 332 := u5x4 h.g51.c7025 (neg2 b67) b329 b330 b331
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b252 : v 252 := u2x1 h.g51.c7017 (neg2 b332)
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  exact u4x4 h.g33.c4095 (neg2 b252) b249 b250 b251

theorem d14196 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b6 : v 6 := u4x0 (d14159 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b62 : ¬ v 62 := u4x0 (d14169 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b57 : v 57 := u4x0 (d14176 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b49 : v 49 := u4x0 (d14187 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b17 : ¬ v 17 := u4x0 (d14190 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b13 : ¬ v 13 := u4x0 (d14194 v h) (neg2 b11) (neg2 b3) (neg2 b1)
  have b19 : ¬ v 19 := u7x0 (d14195 v h) b13 b17 b59 b5 (neg2 b6) (neg2 b1)
  have b198 : v 198 := u9x1 (d14191 v h) b19 b73 b51 (neg2 b49) (neg2 b57) b62 b5 (neg2 b1)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b55 : v 55 := u5x3 h.g19.c2599 b51 b73 b54 (neg2 b92)
  have b63 : v 63 := u5x3 h.g21.c2977 b59 b61 b62 b76
  exact u4x4 h.g9.c762 (neg2 b49) (neg2 b55) (neg2 b57) (neg2 b63)

theorem d14197 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 19 ∨ v 59 ∨ ¬ v 57 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d14196 v h) (neg2 b3) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b62 : v 62 := u5x2 h.g21.c2977 b59 b61 b63 b76
  have b74 : v 74 := u5x2 h.g21.c2959 b59 b61 b63 b76
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  exact u2x2 h.g49.c6851 (neg2 b312) b248

theorem d14198 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 59 ∨ ¬ v 57 ∨ v 195 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d14196 v h) (neg2 b3) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b198 : ¬ v 198 := u6x0 (d14197 v h) b19 b59 (neg2 b57) (neg2 b3) (neg2 b1)
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b94 : ¬ v 94 := u3x1 h.g28.c3738 (neg2 b196) b59
  have b74 : ¬ v 74 := u3x1 h.g28.c3734 (neg2 b196) b19
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b64 : v 64 := u5x4 h.g21.c2961 b59 b61 b74 b63
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  have b145 : ¬ v 145 := u2x0 (d7944 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  exact u7x7 (d13453 v h) (neg2 b71) b145 b217 b16 b253 b254 b2

theorem d14199 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 5 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d14196 v h) (neg2 b3) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b68 : v 68 := u7x0 (d14192 v h) b67 (neg2 b19) b17 b5 (neg2 b6) (neg2 b1)
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b22 : v 22 := u5x1 (d8301 v h) b11 b209 (neg2 b68) b5
  exact u4x4 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b19) (neg2 b22)

theorem d14200 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 5 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b19 : ¬ v 19 := u4x0 (d14199 v h) b5 (neg2 b3) (neg2 b1)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d14196 v h) (neg2 b3) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  exact u6x6 (d14198 v h) b19 b59 (neg2 b57) b195 (neg2 b3) (neg2 b1)

theorem d14201 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d14196 v h) (neg2 b3) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b19 : ¬ v 19 := u4x0 (d14199 v h) b5 (neg2 b3) (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b57 : ¬ v 57 := u4x0 (d14200 v h) b5 (neg2 b3) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b22 : v 22 := u5x1 (d8301 v h) b11 b209 (neg2 b68) b5
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b17 : ¬ v 17 := u4x2 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b22)
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  exact u5x5 h.g52.c7091 (neg2 b75) b337 b338 b339 b340

theorem d14202 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d14196 v h) (neg2 b3) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : v 5 := u3x0 (d14201 v h) (neg2 b3) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b4 : v 4 := u4x1 (d13565 v h) (neg2 b68) b11 b2
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  exact u5x5 h.g12.c1403 b18 (neg2 b73) b22 (neg2 b75) b72

theorem d14203 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d14196 v h) (neg2 b3) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b5 : v 5 := u3x0 (d14201 v h) (neg2 b3) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b68 : ¬ v 68 := u3x0 (d14202 v h) (neg2 b3) (neg2 b1)
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  exact u6x6 (d14198 v h) b19 b59 (neg2 b57) b195 (neg2 b3) (neg2 b1)

theorem d14204 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 5 ∨ v 195 ∨ v 197 ∨ v 23 ∨ v 63 ∨ ¬ v 13 ∨ ¬ v 71 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b113 : ¬ v 113 := u3x0 (d12991 v h) (neg2 b105) (neg2 b5)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b35 : v 35 := u3x2 h.g29.c3752 (neg2 b198) (neg2 b84)
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  exact u5x5 h.g43.c5972 b23 b39 b163 b55 b63

theorem d14205 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 68 ∨ v 67 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  exact u7x7 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33 (neg2 b35)

theorem d14206 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 180 ∨ v 250 ∨ v 142 ∨ v 214 ∨ v 356 ∨ v 59 ∨ v 19 ∨ ¬ v 73 ∨ v 23 ∨ v 63 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inl z))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b141 : ¬ v 141 := u3x0 h.g25.c3378 (neg2 b73) b23
  have b249 : ¬ v 249 := u3x0 h.g32.c4074 (neg2 b73) b23
  have b74 : ¬ v 74 := u3x1 h.g28.c3734 (neg2 b196) b19
  have b94 : ¬ v 94 := u3x1 h.g28.c3738 (neg2 b196) b59
  have b96 : ¬ v 96 := u5x4 h.g21.c2960 b59 b61 b74 b63
  have b76 : v 76 := u5x4 h.g21.c2959 b59 b61 b74 b63
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b144 : ¬ v 144 := u4x0 h.g25.c3399 b141 b142 b143
  exact u10x10 (d13682 v h) b144 b252 b215 b180 b214 b63 b96 b356 b355 b94

theorem d14207 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 19 ∨ ¬ v 73 ∨ v 68 ∨ v 23 ∨ v 11 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b141 : ¬ v 141 := u3x0 h.g25.c3378 (neg2 b73) b23
  have b249 : ¬ v 249 := u3x0 h.g32.c4074 (neg2 b73) b23
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b6 : v 6 := u9x0 (d14204 v h) (neg2 b5) b195 b197 b23 b63 (neg2 b13) (neg2 b71) (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b35 : ¬ v 35 := u6x0 (d14205 v h) (neg2 b6) (neg2 b5) b68 b67 (neg2 b1)
  have b196 : ¬ v 196 := u12x0 (d14206 v h) b180 b250 b142 b214 b356 b59 b19 (neg2 b73) b23 b63 b61
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b144 : ¬ v 144 := u4x0 h.g25.c3399 b141 b142 b143
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  exact u5x5 h.g52.c7091 (neg2 b75) b337 b338 b339 b340

theorem d14208 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 76 ∨ v 5 ∨ v 68 ∨ ¬ v 17 ∨ v 11 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b74 : v 74 := u5x2 h.g21.c2959 b59 b61 b63 b76
  have b62 : v 62 := u5x2 h.g21.c2977 b59 b61 b63 b76
  have b33 : v 33 := u7x5 (d8760 v h) b68 b66 b67 b3 (neg2 b6) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b38 : ¬ v 38 := u4x1 h.g8.c677 (neg2 b33) (neg2 b57) (neg2 b62)
  exact u5x5 h.g16.c1921 b34 b37 b38 b39 b72

theorem d14209 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 59 ∨ ¬ v 6 ∨ v 68 ∨ v 67 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b33 : v 33 := u7x5 (d8760 v h) b68 b66 b67 b3 (neg2 b6) (neg2 b35)
  exact u4x4 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57) (neg2 b59)

theorem d14210 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 5 ∨ v 19 ∨ v 68 ∨ ¬ v 17 ∨ v 11 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b59 : v 59 := u8x0 (d14208 v h) b76 b5 b68 (neg2 b17) b11 (neg2 b57) (neg2 b1)
  have b35 : ¬ v 35 := u7x0 (d14209 v h) (neg2 b59) (neg2 b6) b68 b67 (neg2 b57) (neg2 b1)
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b38 : v 38 := u5x2 h.g16.c1975 b35 (neg2 b81) b39 b76
  have b74 : v 74 := u5x2 h.g16.c1957 b35 (neg2 b81) b39 b76
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b58 : v 58 := u5x0 h.g21.c2896 b61 b62 b63 b72
  exact u4x4 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57) (neg2 b58)

theorem d14211 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 76 ∨ v 35 ∨ ¬ v 50 ∨ v 74 ∨ v 5 ∨ v 68 ∨ ¬ v 17 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b37 : v 37 := u5x1 h.g16.c1984 b35 b74 b39 b76
  have b9 : ¬ v 9 := u4x1 h.g1.c88 (neg2 b1) (neg2 b33) (neg2 b37)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b4 : v 4 := u8x2 (d13483 v h) b9 b3 b5 (neg2 b6) (neg2 b10) b11 (neg2 b1)
  have b53 : ¬ v 53 := u4x3 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50)
  have b41 : v 41 := u9x0 (d13496 v h) b3 b67 (neg2 b4) b68 b5 (neg2 b6) (neg2 b10) (neg2 b1)
  have b45 : v 45 := u5x2 h.g40.c5286 b21 b127 b53 b61
  exact u4x4 h.g7.c620 (neg2 b33) (neg2 b37) (neg2 b41) (neg2 b45)

theorem d14212 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 235 ∨ ¬ v 225 ∨ v 35 ∨ ¬ v 107 ∨ ¬ v 50 ∨ v 127 ∨ v 68 ∨ v 23 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b163 : ¬ v 163 := u7x6 (d10157 v h) b35 b33 b318 b346 b374 (neg2 b225)
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b55 : v 55 := u5x3 h.g43.c5916 b23 b127 b163 b235
  have b373 : v 373 := u7x3 (d10702 v h) b35 b113 b375 (neg2 b107) b114 (neg2 b199)
  have b49 : ¬ v 49 := u4x2 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b55)
  have b34 : v 34 := u3x2 h.g55.c7359 (neg2 b373) (neg2 b158)
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  exact u4x4 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50) (neg2 b53)

theorem d14213 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 50 ∨ v 74 ∨ v 5 ∨ v 68 ∨ ¬ v 17 ∨ v 11 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b137 : ¬ v 137 := u2x0 (d7942 v h) b11
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b235 : ¬ v 235 := u5x4 h.g36.c4668 b5 b35 b153 (neg2 b199)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b33 : v 33 := u11x0 (d14212 v h) b235 (neg2 b225) b35 (neg2 b107) (neg2 b50) b127 b68 b23 b11 (neg2 b1)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b76 : v 76 := u10x1 (d14211 v h) (neg2 b33) b35 (neg2 b50) b74 b5 b68 (neg2 b17) b11 (neg2 b1)
  have b22 : v 22 := u8x0 (d11785 v h) b173 b209 b137 b138 (neg2 b75) b245 (neg2 b76)
  have b62 : ¬ v 62 := u4x3 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b58 : v 58 := u5x0 h.g21.c2896 b61 b62 b63 b72
  have b34 : v 34 := u5x0 h.g15.c1867 b69 b38 b39 b72
  exact u4x4 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57) (neg2 b58)

theorem d14214 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 73 ∨ v 68 ∨ ¬ v 17 ∨ v 11 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b5 : ¬ v 5 := u8x0 (d14207 v h) b19 (neg2 b73) b68 b23 b11 (neg2 b57) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b198 : ¬ v 198 := u8x0 (d14210 v h) b5 b19 b68 (neg2 b17) b11 (neg2 b57) (neg2 b1)
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b74 : ¬ v 74 := u3x1 h.g28.c3734 (neg2 b196) b19
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b35 : v 35 := u9x0 (d14213 v h) (neg2 b50) b74 b5 b68 (neg2 b17) b11 (neg2 b57) (neg2 b1)
  have b33 : v 33 := u7x5 (d8760 v h) b68 b66 b67 b3 (neg2 b6) (neg2 b35)
  have b59 : ¬ v 59 := u7x1 (d14209 v h) (neg2 b35) (neg2 b6) b68 b67 (neg2 b57) (neg2 b1)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b94 : ¬ v 94 := u3x1 h.g28.c3738 (neg2 b196) b59
  have b64 : v 64 := u5x4 h.g21.c2961 b59 b61 b74 b63
  have b96 : ¬ v 96 := u5x4 h.g21.c2960 b59 b61 b74 b63
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b145 : ¬ v 145 := u2x0 (d7944 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b12 : v 12 := u6x1 (d12826 v h) (neg2 b71) b261 b247 (neg2 b90) b11
  have b16 : v 16 := u7x3 (d13453 v h) (neg2 b71) b145 b217 b253 b254 b2
  have b38 : ¬ v 38 := u4x3 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35)
  have b62 : ¬ v 62 := u4x2 h.g4.c363 (neg2 b12) (neg2 b16) (neg2 b64)
  have b34 : v 34 := u5x0 h.g15.c1867 b69 b38 b39 b72
  have b58 : v 58 := u5x0 h.g21.c2896 b61 b62 b63 b72
  exact u4x4 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57) (neg2 b58)

theorem d14215 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 68 ∨ ¬ v 17 ∨ v 67 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b57)
  have b5 : ¬ v 5 := u4x1 h.g0.c30 (neg2 b1) (neg2 b17) (neg2 b19)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  exact u9x9 (d12749 v h) (neg2 b199) b2 b68 (neg2 b17) (neg2 b35) b67 (neg2 b19) b59 b101

end Cached8101.EightSquare
