import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup42

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d20879 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 34 ∨ ¬ v 116 ∨ v 3 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : v 79 := u9x0 (d20868 v h) (neg2 b116) b3 (neg2 b2) b41 b80 (neg2 b17) b189 b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b78 : ¬ v 78 := u8x0 (d20869 v h) b124 (neg2 b79) b3 (neg2 b2) b41 b189 b25
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b29 : ¬ v 29 := u11x0 (d20872 v h) (neg2 b26) b34 (neg2 b116) b3 (neg2 b2) b41 b80 (neg2 b17) b189 b25
  have b30 : v 30 := u5x2 h.g14.c1593 b25 b29 (neg2 b79) b68
  have b66 : v 66 := u6x5 (d7588 v h) b25 b29 b80 b68 b78
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b27 : ¬ v 27 := u8x0 (d20875 v h) (neg2 b38) (neg2 b30) (neg2 b26) b3 b41 b189 b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u9x0 (d20877 v h) b107 b27 b78 b72 b3 (neg2 b2) b80 b25
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b35 : ¬ v 35 := u8x1 (d17607 v h) b29 b80 b68 b25 (neg2 b6) (neg2 b106) (neg2 b79)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  have b43 : v 43 := u8x0 (d20878 v h) b35 (neg2 b5) b27 b78 (neg2 b70) b80 b25
  have b8 : ¬ v 8 := u7x0 (d18201 v h) (neg2 b43) b77 b80 (neg2 b5) b78 (neg2 b6)
  have b51 : ¬ v 51 := u7x0 (d10878 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  exact u5x5 h.g38.c4834 b27 b35 b168 b51 b59

theorem d20880 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 116 ∨ v 3 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u9x0 (d20868 v h) (neg2 b116) b3 (neg2 b2) b41 b80 (neg2 b17) b189 b25
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b78 : ¬ v 78 := u8x0 (d20869 v h) b124 (neg2 b79) b3 (neg2 b2) b41 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b26 : ¬ v 26 := u10x0 (d20879 v h) b34 (neg2 b116) b3 (neg2 b2) b41 b80 (neg2 b17) b189 b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b7 : ¬ v 7 := u10x3 (d20758 v h) b101 b26 b157 b80 b41 (neg2 b17) b78 (neg2 b2) b25
  have b67 : v 67 := u7x3 (d19020 v h) b41 b68 b156 b157 b3 b101
  exact u4x4 (d12032 v h) b7 (neg2 b67) b112 b110

theorem d20881 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 3 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b79 : v 79 := u9x0 (d20868 v h) (neg2 b116) b3 (neg2 b2) b41 b80 (neg2 b17) b189 b25
  have b34 : v 34 := u9x0 (d20880 v h) (neg2 b116) b3 (neg2 b2) b41 b80 (neg2 b17) b189 b25
  have b4 : ¬ v 4 := u6x0 (d17395 v h) (neg2 b2) (neg2 b34) (neg2 b6) b153 b189
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b26 : v 26 := u3x2 h.g25.c3478 (neg2 b156) (neg2 b79)
  have b29 : ¬ v 29 := u6x0 (d19605 v h) (neg2 b34) (neg2 b26) (neg2 b2) b189 b153
  have b30 : ¬ v 30 := u6x0 (d19604 v h) (neg2 b34) (neg2 b2) b153 (neg2 b26) b189
  exact u5x5 h.g14.c1593 b25 b29 b30 (neg2 b79) b68

theorem d20882 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b116 : ¬ v 116 := u8x0 (d20881 v h) b3 (neg2 b2) b41 b80 (neg2 b17) b189 b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  exact u9x9 (d20664 v h) b80 b3 (neg2 b115) b101 (neg2 b17) b79 b41 (neg2 b2) b77

theorem d20883 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 3 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ ¬ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : ¬ v 70 := u7x6 (d19143 v h) b80 b79 b41 (neg2 b17) (neg2 b3) b25
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b20 : ¬ v 20 := u7x1 (d18224 v h) b80 b25 b79 (neg2 b69) (neg2 b17) (neg2 b3)
  have b74 : ¬ v 74 := u5x2 h.g13.c1445 b20 b77 b79 b80
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  exact u7x7 (d20456 v h) (neg2 b5) b80 (neg2 b73) (neg2 b69) (neg2 b6) b79 (neg2 b2)

theorem d20884 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 153 ∨ ¬ v 26 ∨ ¬ v 79 ∨ ¬ v 29 ∨ v 189 ∨ v 85 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : v 76 := u9x8 (d20680 v h) (neg2 b26) b153 (neg2 b29) (neg2 b79) b189 b85 (neg2 b78) (neg2 b2)
  have b27 : ¬ v 27 := u6x3 (d20629 v h) (neg2 b26) b189 b153 (neg2 b29) (neg2 b2)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  exact u8x8 (d20584 v h) (neg2 b2) (neg2 b79) (neg2 b76) b160 b124 b196 (neg2 b26) b106

theorem d20885 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 26 ∨ v 152 ∨ ¬ v 79 ∨ ¬ v 2 ∨ v 85 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  exact u8x8 (d20884 v h) (neg2 b78) b153 (neg2 b26) (neg2 b79) (neg2 b29) b189 b85 (neg2 b2)

theorem d20886 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 3 ∨ v 41 ∨ v 80 ∨ ¬ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : ¬ v 70 := u7x6 (d19308 v h) b80 b41 b78 (neg2 b17) (neg2 b3) b25
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b74 : ¬ v 74 := u7x4 (d18165 v h) b80 b78 b25 (neg2 b69) (neg2 b17) (neg2 b3)
  exact u2x2 h.g22.c3135 (neg2 b106) b74

theorem d20892 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 168 ∨ v 167 ∨ ¬ v 78 ∨ ¬ v 79 ∨ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  exact u5x5 (d17176 v h) b85 (neg2 b168) b167 b165 b166

theorem d20893 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 5 ∨ v 230 ∨ v 194 ∨ v 158 ∨ v 153 ∨ v 189 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b10 : v 10 := u5x0 h.g40.c5233 b37 b158 b194 b230
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d20894 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 37 ∨ ¬ v 73 ∨ v 230 ∨ v 194 ∨ v 158 ∨ ¬ v 69 ∨ ¬ v 29 ∨ ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b40 : v 40 := u5x1 h.g44.c6208 b16 b158 b194 b230
  have b148 : ¬ v 148 := u5x1 h.g44.c6181 b16 b158 b194 b230
  have b32 : ¬ v 32 := u4x1 h.g6.c529 (neg2 b29) (neg2 b37) (neg2 b40)
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b256 : v 256 := u8x2 (d17392 v h) (neg2 b69) b148 b182 b218 b219 b183 b16
  exact u5x5 (d20733 v h) (neg2 b256) b254 b255 (neg2 b73) (neg2 b2)

theorem d20895 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 230 ∨ v 194 ∨ v 158 ∨ v 107 ∨ ¬ v 69 ∨ v 153 ∨ ¬ v 29 ∨ ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 2 ∨ v 85 ∨ ¬ v 17 ∨ v 189 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b37 : v 37 := u8x0 (d20893 v h) (neg2 b5) b230 b194 b158 b153 b189 (neg2 b6)
  have b16 : v 16 := u11x0 (d20894 v h) (neg2 b37) (neg2 b73) b230 b194 b158 (neg2 b69) (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b2)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b32 : ¬ v 32 := u4x1 h.g6.c529 (neg2 b29) (neg2 b37) (neg2 b40)
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b184 : v 184 := u8x1 (d20661 v h) (neg2 b73) b255 b219 b24 b254 b218 b148
  exact u4x4 (d17208 v h) b85 (neg2 b184) b182 b183

theorem d20896 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 27 ∨ ¬ v 74 ∨ v 230 ∨ v 194 ∨ v 158 ∨ ¬ v 69 ∨ v 153 ∨ v 167 ∨ ¬ v 84 ∨ ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 2 ∨ v 85 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b35 : ¬ v 35 := u4x2 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b37)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b75 : ¬ v 75 := u5x3 h.g13.c1448 b20 b77 (neg2 b74) b80
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b168 : ¬ v 168 := u6x1 (d20892 v h) b28 b167 (neg2 b78) (neg2 b79) b85
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b16 : ¬ v 16 := u7x2 (d19613 v h) (neg2 b36) (neg2 b8) b189 b153 (neg2 b6) (neg2 b5)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b11 : v 11 := u4x3 (d7922 v h) b80 b13 b7
  have b40 : v 40 := u5x1 h.g44.c6208 b16 b158 b194 b230
  have b73 : ¬ v 73 := u11x2 (d20894 v h) b16 (neg2 b37) b230 b194 b158 (neg2 b69) (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b2)
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b24 : ¬ v 24 := u4x1 h.g5.c420 (neg2 b23) (neg2 b39) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g6.c529 (neg2 b29) (neg2 b37) (neg2 b40)
  have b38 : v 38 := u5x2 h.g16.c1943 b35 b73 b75 (neg2 b84)
  have b266 : v 266 := u3x1 (d12734 v h) (neg2 b271) (neg2 b261)
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b15 : ¬ v 15 := u4x1 h.g1.c111 (neg2 b11) (neg2 b38) (neg2 b40)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  exact u6x6 (d18435 v h) (neg2 b79) b15 b218 b184 b254 b32

theorem d20897 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 121 ∨ ¬ v 116 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b50 : v 50 := u3x2 h.g23.c3256 (neg2 b121) (neg2 b92)
  exact u3x3 (d20383 v h) (neg2 b49) (neg2 b17) (neg2 b50)

theorem d20898 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ ¬ v 116 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u7x0 (d20882 v h) (neg2 b2) b41 b80 (neg2 b17) b189 b25
  have b79 : v 79 := u7x0 (d20883 v h) (neg2 b3) (neg2 b2) b41 b80 (neg2 b17) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b78 : v 78 := u6x0 (d20886 v h) (neg2 b3) b41 b80 (neg2 b17) b25
  have b26 : ¬ v 26 := u8x1 (d20885 v h) (neg2 b78) b152 (neg2 b79) (neg2 b2) b85 b189 b25
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b92 : ¬ v 92 := u4x0 (d20897 v h) (neg2 b121) (neg2 b116) (neg2 b17)
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b203 : ¬ v 203 := u2x0 h.g29.c3780 b92
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b106 : v 106 := u16x0 (d20895 v h) b230 b194 b158 b107 (neg2 b69) b153 (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b3) (neg2 b2) b85 (neg2 b17) b189 (neg2 b6)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b8 : ¬ v 8 := u19x0 (d20896 v h) (neg2 b27) (neg2 b74) b230 b194 b158 (neg2 b69) b153 b167 (neg2 b84) (neg2 b78) (neg2 b79) (neg2 b3) (neg2 b2) b85 b80 (neg2 b17) b189 b25
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b240 : ¬ v 240 := u6x0 (d16982 v h) b28 b315 (neg2 b78) b314 b313
  have b204 : ¬ v 204 := u5x3 (d17232 v h) b89 b203 b201 b202
  exact u4x4 (d8038 v h) b204 b25 b41 b240

theorem d20899 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u7x0 (d20882 v h) (neg2 b2) b41 b80 (neg2 b17) b189 b25
  have b78 : v 78 := u6x0 (d20886 v h) (neg2 b3) b41 b80 (neg2 b17) b25
  have b79 : v 79 := u7x0 (d20883 v h) (neg2 b3) (neg2 b2) b41 b80 (neg2 b17) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b26 : ¬ v 26 := u8x1 (d20885 v h) (neg2 b78) b152 (neg2 b79) (neg2 b2) b85 b189 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b230 : v 230 := u8x0 (d20898 v h) (neg2 b116) (neg2 b2) b41 b80 (neg2 b17) b189 b25
  have b229 : v 229 := u6x5 (d16907 v h) b26 (neg2 b78) b226 (neg2 b230) b228
  have b96 : v 96 := u2x1 h.g31.c3946 (neg2 b229)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b58 : v 58 := u3x2 h.g23.c3257 (neg2 b121) (neg2 b96)
  exact u3x3 (d20381 v h) (neg2 b58) (neg2 b57) (neg2 b17)

theorem d20900 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 41 ∨ v 25 ∨ v 80 ∨ ¬ v 17 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u7x0 (d20882 v h) (neg2 b2) b41 b80 (neg2 b17) b189 b25
  have b79 : v 79 := u7x0 (d20883 v h) (neg2 b3) (neg2 b2) b41 b80 (neg2 b17) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b78 : v 78 := u6x0 (d20886 v h) (neg2 b3) b41 b80 (neg2 b17) b25
  have b116 : ¬ v 116 := u7x0 (d20899 v h) (neg2 b2) b41 b80 (neg2 b17) b189 b25
  exact u4x4 (d17111 v h) b116 b115 b25 (neg2 b78)

theorem d20901 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b2 : ¬ v 2 := u6x0 (d20900 v h) b41 b25 b80 (neg2 b17) b189
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b78 : ¬ v 78 := u7x0 (d20827 v h) (neg2 b17) b41 b80 (neg2 b34) b2 b25
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : ¬ v 3 := u7x4 (d19308 v h) b80 b41 b78 (neg2 b17) b25 (neg2 b70)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b26 : ¬ v 26 := u11x3 (d18961 v h) (neg2 b34) b188 b33 b80 b68 b2 b157 b3 b25 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b4 : ¬ v 4 := u9x1 (d19403 v h) b157 b156 b33 (neg2 b34) b2 b41 b3 b101
  exact u6x6 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158) b154

theorem d20902 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 68 ∨ v 3 ∨ v 79 ∨ ¬ v 2 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b27 : ¬ v 27 := u6x3 (d20629 v h) (neg2 b26) b189 b153 (neg2 b29) (neg2 b2)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : ¬ v 5 := u7x5 (d15290 v h) b80 (neg2 b8) b79 b77 b27 (neg2 b6)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  exact u5x5 h.g10.c1093 b3 b10 (neg2 b70) b67 b68

theorem d20903 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 70 ∨ ¬ v 26 ∨ v 79 ∨ ¬ v 2 ∨ v 80 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : v 27 := u7x4 (d18720 v h) b79 b80 (neg2 b5) (neg2 b6) b77 (neg2 b70)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d20904 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 3 ∨ v 79 ∨ ¬ v 2 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : ¬ v 5 := u7x0 (d20903 v h) (neg2 b70) (neg2 b26) b79 (neg2 b2) b80 b25
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b29 : ¬ v 29 := u8x0 (d20902 v h) b68 b3 b79 (neg2 b2) b80 b189 b25
  have b31 : v 31 := u5x3 h.g14.c1587 b25 b29 (neg2 b78) b68
  have b67 : v 67 := u5x3 h.g14.c1581 b25 b29 (neg2 b78) b68
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b27 : ¬ v 27 := u4x0 h.g6.c521 (neg2 b31) (neg2 b35) (neg2 b39)
  exact u3x3 h.g22.c3138 (neg2 b106) (neg2 b78) b27

theorem d20905 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u5x0 (d20901 v h) b80 (neg2 b17) b189 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b3 : ¬ v 3 := u6x0 (d20710 v h) (neg2 b17) b79 b80 (neg2 b41) b77
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b5 : ¬ v 5 := u7x0 (d20903 v h) (neg2 b70) (neg2 b26) b79 (neg2 b2) b80 b25
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b68 : v 68 := u7x0 (d20904 v h) b3 b79 (neg2 b2) b80 b189 b25
  have b126 : ¬ v 126 := u3x0 h.g24.c3284 (neg2 b68) b5
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b82 : ¬ v 82 := u5x2 h.g16.c2014 b36 b77 b79 b80
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  have b7 : v 7 := u4x0 (d19599 v h) b36 b189 b153
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b74 : ¬ v 74 := u5x2 h.g13.c1445 b20 b77 b79 b80
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  exact u10x10 (d16293 v h) b5 b19 b126 b162 b234 b198 b160 b196 b124 b106

theorem d20906 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 116 ∨ ¬ v 29 ∨ ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 2 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u5x0 h.g14.c1611 b69 (neg2 b78) (neg2 b79) b72
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b27 : ¬ v 27 := u6x3 (d20629 v h) (neg2 b26) b189 b153 (neg2 b29) (neg2 b2)
  have b76 : v 76 := u11x10 (d20735 v h) (neg2 b26) b153 (neg2 b17) b189 (neg2 b84) (neg2 b29) (neg2 b79) (neg2 b41) (neg2 b78) (neg2 b2)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  exact u8x8 (d20584 v h) (neg2 b2) (neg2 b79) (neg2 b76) b160 b124 b196 (neg2 b26) b106

theorem d20907 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 26 ∨ ¬ v 84 ∨ ¬ v 29 ∨ ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 2 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b27 : ¬ v 27 := u6x3 (d20629 v h) (neg2 b26) b189 b153 (neg2 b29) (neg2 b2)
  have b76 : v 76 := u11x10 (d20735 v h) (neg2 b26) b153 (neg2 b17) b189 (neg2 b84) (neg2 b29) (neg2 b79) (neg2 b41) (neg2 b78) (neg2 b2)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  exact u8x8 (d20584 v h) (neg2 b2) (neg2 b79) (neg2 b76) b160 b124 b196 (neg2 b26) b106

theorem d20908 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : v 79 := u6x0 (d20905 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b41 : v 41 := u5x0 (d20901 v h) b80 (neg2 b17) b189 b25
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b153 : v 153 := u10x0 (d20907 v h) (neg2 b26) (neg2 b84) (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b2) (neg2 b41) (neg2 b17) b189
  have b152 : v 152 := u5x3 (d17164 v h) b25 (neg2 b78) (neg2 b153) b151
  have b33 : v 33 := u3x2 h.g25.c3454 (neg2 b152) (neg2 b84)
  have b22 : ¬ v 22 := u6x0 (d20577 v h) (neg2 b33) b189 (neg2 b41) (neg2 b2) (neg2 b17)
  have b23 : ¬ v 23 := u6x0 (d20738 v h) (neg2 b33) (neg2 b17) b189 (neg2 b41) (neg2 b2)
  have b20 : ¬ v 20 := u6x0 (d20739 v h) (neg2 b33) (neg2 b17) b189 (neg2 b41) (neg2 b2)
  exact u5x5 h.g13.c1514 b20 b21 b22 b23 b80

theorem d20909 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 106 ∨ v 153 ∨ v 85 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 84 ∨ ¬ v 29 ∨ ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 2 ∨ ¬ v 17 ∨ v 189 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  exact u16x16 (d20895 v h) b106 b230 b194 b158 b107 (neg2 b69) b153 (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b3) (neg2 b2) b85 (neg2 b17) b189 (neg2 b6)

theorem d20912 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 34 ∨ v 153 ∨ ¬ v 2 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  exact u4x4 (d19599 v h) b7 b36 b189 b153

theorem d20913 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 153 ∨ v 85 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 84 ∨ ¬ v 29 ∨ ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b34 : v 34 := u14x0 (d20909 v h) b106 b153 b85 b26 (neg2 b3) (neg2 b84) (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b2) (neg2 b17) b189 (neg2 b6)
  have b23 : ¬ v 23 := u5x0 (d20736 v h) (neg2 b34) b153 b189 (neg2 b2)
  have b20 : ¬ v 20 := u5x0 (d20912 v h) (neg2 b34) b153 (neg2 b2) b189
  have b22 : v 22 := u5x2 h.g13.c1487 b20 (neg2 b73) b23 b80
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b38 : ¬ v 38 := u3x0 (d20399 v h) (neg2 b22) (neg2 b34)
  exact u4x4 (d19538 v h) b11 b38 b189 b153

theorem d20914 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 153 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u6x0 (d20905 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b41 : v 41 := u5x0 (d20901 v h) b80 (neg2 b17) b189 b25
  have b3 : v 3 := u9x0 (d20906 v h) (neg2 b116) (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b2) (neg2 b41) (neg2 b17) b189
  have b26 : ¬ v 26 := u7x0 (d20908 v h) (neg2 b78) (neg2 b2) b80 (neg2 b17) b189 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b106 : v 106 := u14x0 (d20913 v h) b153 b85 b26 (neg2 b3) (neg2 b84) (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b2) b80 (neg2 b17) b189 (neg2 b6)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b92 : ¬ v 92 := u4x0 (d20897 v h) (neg2 b121) (neg2 b116) (neg2 b17)
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b203 : ¬ v 203 := u2x0 h.g29.c3780 b92
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b8 : ¬ v 8 := u19x0 (d20896 v h) (neg2 b27) (neg2 b74) b230 b194 b158 (neg2 b69) b153 b167 (neg2 b84) (neg2 b78) (neg2 b79) (neg2 b3) (neg2 b2) b85 b80 (neg2 b17) b189 b25
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b240 : ¬ v 240 := u6x0 (d16982 v h) b28 b315 (neg2 b78) b314 b313
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b204 : v 204 := u5x3 h.g36.c4600 b26 b34 b42 b240
  exact u5x5 (d17232 v h) b89 b203 b201 (neg2 b204) b202

theorem d20915 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u5x0 (d20901 v h) b80 (neg2 b17) b189 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b26 : ¬ v 26 := u7x0 (d20908 v h) (neg2 b78) (neg2 b2) b80 (neg2 b17) b189 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b79 : v 79 := u6x0 (d20905 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b3 : v 3 := u9x0 (d20906 v h) (neg2 b116) (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b2) (neg2 b41) (neg2 b17) b189
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : v 106 := u14x0 (d20913 v h) b153 b85 b26 (neg2 b3) (neg2 b84) (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b2) b80 (neg2 b17) b189 (neg2 b6)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b34 : v 34 := u8x0 (d20914 v h) b153 (neg2 b78) (neg2 b2) b80 (neg2 b17) b189 b25
  have b23 : ¬ v 23 := u5x0 (d20736 v h) (neg2 b34) b153 b189 (neg2 b2)
  have b20 : ¬ v 20 := u5x0 (d20912 v h) (neg2 b34) b153 (neg2 b2) b189
  exact u5x5 h.g13.c1451 b20 b77 (neg2 b74) b23 b80

theorem d20916 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 2 ∨ ¬ v 41 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b22 : ¬ v 22 := u6x0 (d20577 v h) (neg2 b33) b189 (neg2 b41) (neg2 b2) (neg2 b17)
  have b23 : ¬ v 23 := u6x0 (d20738 v h) (neg2 b33) (neg2 b17) b189 (neg2 b41) (neg2 b2)
  have b20 : ¬ v 20 := u6x0 (d20739 v h) (neg2 b33) (neg2 b17) b189 (neg2 b41) (neg2 b2)
  exact u5x5 h.g13.c1460 b20 b77 b22 b23 b80

theorem d20917 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b41 : v 41 := u5x0 (d20901 v h) b80 (neg2 b17) b189 b25
  have b33 : ¬ v 33 := u7x0 (d20916 v h) (neg2 b2) (neg2 b41) b80 (neg2 b17) b189 b77
  have b79 : v 79 := u6x0 (d20905 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b153 : v 153 := u7x0 (d20915 v h) (neg2 b78) (neg2 b2) b80 (neg2 b17) b189 b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b152 : v 152 := u5x3 (d17164 v h) b25 (neg2 b78) (neg2 b153) b151
  exact u3x3 h.g25.c3454 (neg2 b152) (neg2 b84) b33

theorem d20919 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 74 ∨ ¬ v 73 ∨ v 21 ∨ v 72 ∨ v 69 ∨ v 153 ∨ ¬ v 26 ∨ ¬ v 84 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b41 : v 41 := u5x0 (d20901 v h) b80 (neg2 b17) b189 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b78 : ¬ v 78 := u6x0 (d20917 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b79 : v 79 := u6x0 (d20905 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b46 : v 46 := u5x2 h.g17.c2192 b42 b69 b47 b72
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b11 : ¬ v 11 := u4x1 h.g1.c132 (neg2 b7) (neg2 b44) (neg2 b46)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b36 : ¬ v 36 := u4x0 h.g7.c636 (neg2 b38) (neg2 b44) (neg2 b46)
  have b239 : ¬ v 239 := u3x0 h.g32.c4017 (neg2 b84) b36
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b240 : ¬ v 240 := u6x2 (d17285 v h) b20 (neg2 b73) b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17236 v h) b20 (neg2 b73) b203 b201 b202
  have b168 : ¬ v 168 := u6x2 (d17180 v h) b20 (neg2 b73) b167 b165 b166
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  exact u4x4 (d17376 v h) b25 b271 b272 b270

theorem d20920 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 3 ∨ v 153 ∨ ¬ v 26 ∨ ¬ v 116 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b78 : ¬ v 78 := u6x0 (d20917 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : v 79 := u6x0 (d20905 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b27 : ¬ v 27 := u6x3 (d20629 v h) (neg2 b26) b189 b153 (neg2 b29) (neg2 b2)
  have b30 : ¬ v 30 := u6x3 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b2) b189
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u9x0 (d20877 v h) b107 b27 b78 b72 b3 (neg2 b2) b80 b25
  have b73 : v 73 := u5x1 h.g15.c1703 b27 b30 (neg2 b79) b32
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : v 20 := u14x0 (d20919 v h) (neg2 b74) (neg2 b73) b21 b72 b69 b153 (neg2 b26) (neg2 b84) (neg2 b2) b80 (neg2 b17) b189 b25
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b12 : ¬ v 12 := u6x2 (d19441 v h) (neg2 b37) (neg2 b6) b189 (neg2 b10) b153
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b8 : ¬ v 8 := u4x0 h.g3.c271 (neg2 b10) (neg2 b36) (neg2 b37)
  have b14 : v 14 := u5x3 h.g11.c1216 b8 b77 b12 b80
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d20921 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 106 ∨ v 72 ∨ v 3 ∨ v 78 ∨ ¬ v 79 ∨ ¬ v 2 ∨ v 80 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  exact u9x9 (d20877 v h) b106 b107 b27 b78 b72 b3 (neg2 b2) b80 b25

theorem d20922 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 30 ∨ v 153 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b35 : ¬ v 35 := u4x2 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b38)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  exact u4x4 (d19535 v h) b5 b35 b189 b153

theorem d20923 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 153 ∨ ¬ v 26 ∨ ¬ v 116 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b78 : ¬ v 78 := u6x0 (d20917 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b79 : v 79 := u6x0 (d20905 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b29 : ¬ v 29 := u10x0 (d20920 v h) b3 b153 (neg2 b26) (neg2 b116) (neg2 b2) b80 (neg2 b17) b189 b25
  have b30 : v 30 := u5x2 h.g14.c1593 b25 b29 (neg2 b79) b68
  have b66 : v 66 := u6x5 (d7588 v h) b25 b29 b80 b68 b78
  have b27 : ¬ v 27 := u6x0 (d20922 v h) (neg2 b30) b153 (neg2 b26) (neg2 b2) b189
  have b106 : v 106 := u9x1 (d20921 v h) b27 b72 b3 b78 (neg2 b79) (neg2 b2) b80 b25
  have b35 : ¬ v 35 := u8x1 (d17607 v h) b29 b80 b68 b25 (neg2 b6) (neg2 b106) (neg2 b79)
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b43 : v 43 := u8x0 (d20878 v h) b35 (neg2 b5) b27 b78 (neg2 b70) b80 b25
  have b8 : ¬ v 8 := u7x0 (d18201 v h) (neg2 b43) b77 b80 (neg2 b5) b78 (neg2 b6)
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b51 : ¬ v 51 := u7x0 (d10878 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  exact u5x5 h.g38.c4834 b27 b35 b168 b51 b59

theorem d20924 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 78 ∨ ¬ v 41 ∨ v 77 ∨ v 80 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : ¬ v 8 := u7x3 (d15478 v h) (neg2 b41) b80 b78 b77 (neg2 b3) (neg2 b17)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b20 : ¬ v 20 := u8x1 (d15469 v h) (neg2 b41) b80 b78 b8 b77 (neg2 b3) (neg2 b17)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  exact u5x5 h.g13.c1442 b20 b77 b78 b23 b80

theorem d20925 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 9 ∨ v 37 ∨ v 45 ∨ ¬ v 7 ∨ v 226 ∨ v 190 ∨ v 229 ∨ v 193 ∨ v 192 ∨ v 228 ∨ ¬ v 70 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  exact u5x5 h.g40.c5251 b10 b37 b45 b194 b230

theorem d20926 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 34 ∨ ¬ v 29 ∨ ¬ v 116 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : v 41 := u5x0 (d20901 v h) b80 (neg2 b17) b189 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u6x0 (d20917 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b3 : ¬ v 3 := u6x0 (d20924 v h) b78 (neg2 b41) b77 b80 (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b79 : v 79 := u6x0 (d20905 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b26 : ¬ v 26 := u9x2 (d20923 v h) b3 b153 (neg2 b116) (neg2 b2) b80 (neg2 b17) b189 b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b190 : ¬ v 190 := u3x0 h.g28.c3696 (neg2 b85) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b27 : ¬ v 27 := u5x1 (d19322 v h) (neg2 b30) b189 b153 (neg2 b29)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b70 : v 70 := u5x2 h.g14.c1602 b26 b69 (neg2 b79) b72
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b46 : v 46 := u5x2 h.g17.c2192 b42 b69 b47 b72
  have b11 : ¬ v 11 := u4x1 h.g1.c132 (neg2 b7) (neg2 b44) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g6.c555 (neg2 b29) (neg2 b30) (neg2 b46)
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b37 : ¬ v 37 := u4x2 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b38)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b8 : ¬ v 8 := u13x0 (d20925 v h) (neg2 b9) b37 b45 (neg2 b7) b226 b190 b229 b193 b192 b228 (neg2 b70) (neg2 b2)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b35 : ¬ v 35 := u4x2 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b39)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b43 : v 43 := u8x0 (d20878 v h) b35 (neg2 b5) b27 b78 (neg2 b70) b80 b25
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d20927 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 36 ∨ v 153 ∨ v 189 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d20928 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 29 ∨ ¬ v 116 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b41 : v 41 := u5x0 (d20901 v h) b80 (neg2 b17) b189 b25
  have b78 : ¬ v 78 := u6x0 (d20917 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b3 : ¬ v 3 := u6x0 (d20924 v h) b78 (neg2 b41) b77 b80 (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b79 : v 79 := u6x0 (d20905 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b26 : ¬ v 26 := u9x2 (d20923 v h) b3 b153 (neg2 b116) (neg2 b2) b80 (neg2 b17) b189 b25
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b70 : v 70 := u5x2 h.g14.c1602 b26 b69 (neg2 b79) b72
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b23 : ¬ v 23 := u9x0 (d20926 v h) b34 (neg2 b29) (neg2 b116) (neg2 b2) b80 (neg2 b17) b189 b25
  have b20 : v 20 := u5x0 h.g13.c1442 b77 b78 b23 b80
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b8 : ¬ v 8 := u6x0 (d20927 v h) (neg2 b10) (neg2 b36) b153 b189 (neg2 b6)
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b9 : ¬ v 9 := u4x0 h.g0.c24 (neg2 b13) (neg2 b10) (neg2 b14)
  have b37 : ¬ v 37 := u4x2 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b38)
  exact u4x4 (d19537 v h) b37 b9 b153 b189

theorem d20929 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 153 ∨ v 78 ∨ ¬ v 2 ∨ v 80 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : ¬ v 21 := u5x4 (d20428 v h) (neg2 b34) (neg2 b2) b153 b189
  have b23 : ¬ v 23 := u5x0 (d20736 v h) (neg2 b34) b153 b189 (neg2 b2)
  have b20 : ¬ v 20 := u5x0 (d20912 v h) (neg2 b34) b153 (neg2 b2) b189
  exact u5x5 h.g13.c1496 b20 b21 b78 b23 b80

theorem d20930 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 8 ∨ ¬ v 70 ∨ v 68 ∨ v 3 ∨ v 110 ∨ v 112 ∨ v 189 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b10 : ¬ v 10 := u6x1 (d20927 v h) (neg2 b8) (neg2 b36) b153 b189 (neg2 b6)
  exact u5x5 h.g10.c1093 b3 b10 (neg2 b70) b67 b68

theorem d20931 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 106 ∨ ¬ v 70 ∨ v 68 ∨ v 3 ∨ v 78 ∨ ¬ v 2 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b7 : v 7 := u9x0 (d20930 v h) (neg2 b8) (neg2 b70) b68 b3 b110 b112 b189 (neg2 b6)
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  exact u2x2 h.g22.c3143 (neg2 b107) b75

theorem d20932 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ ¬ v 85 ∨ ¬ v 70 ∨ ¬ v 30 ∨ v 72 ∨ v 68 ∨ ¬ v 84 ∨ v 3 ∨ v 78 ∨ ¬ v 79 ∨ ¬ v 2 ∨ v 42 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d20929 v h) b153 b78 (neg2 b2) b80 b189
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : v 27 := u9x0 (d20921 v h) b106 b72 b3 b78 (neg2 b79) (neg2 b2) b80 b25
  have b8 : ¬ v 8 := u10x0 (d20931 v h) b106 (neg2 b70) b68 b3 b78 (neg2 b2) b80 b189 b25
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b46 : v 46 := u5x2 h.g17.c2213 b42 (neg2 b85) b71 b72
  have b35 : ¬ v 35 := u4x2 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b38)
  have b43 : ¬ v 43 := u4x2 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b46)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b107 : v 107 := u4x1 (d17358 v h) b106 (neg2 b85) b43
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  exact u3x3 (d20413 v h) (neg2 b7) (neg2 b20) (neg2 b2)

theorem d20933 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 70 ∨ v 68 ∨ v 3 ∨ v 110 ∨ v 112 ∨ v 189 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u9x0 (d20930 v h) (neg2 b8) (neg2 b70) b68 b3 b110 b112 b189 (neg2 b6)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d20934 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 148 ∨ ¬ v 44 ∨ v 218 ∨ ¬ v 27 ∨ ¬ v 7 ∨ v 254 ∨ ¬ v 5 ∨ ¬ v 85 ∨ v 261 ∨ ¬ v 79 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b48 : ¬ v 48 := u4x3 h.g1.c134 (neg2 b7) (neg2 b15) (neg2 b44)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b256 : ¬ v 256 := u5x2 (d17316 v h) (neg2 b85) b48 b254 b255
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b220 : ¬ v 220 := u5x2 (d17268 v h) (neg2 b85) b48 b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d20935 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b41 : v 41 := u5x0 (d20901 v h) b80 (neg2 b17) b189 b25
  have b78 : ¬ v 78 := u6x0 (d20917 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b3 : ¬ v 3 := u6x0 (d20924 v h) b78 (neg2 b41) b77 b80 (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d20929 v h) b153 b78 (neg2 b2) b80 b189
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b33 : ¬ v 33 := u7x0 (d20916 v h) (neg2 b2) (neg2 b41) b80 (neg2 b17) b189 b77
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b79 : v 79 := u6x0 (d20905 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b26 : ¬ v 26 := u9x2 (d20923 v h) b3 b153 (neg2 b116) (neg2 b2) b80 (neg2 b17) b189 b25
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b70 : v 70 := u5x2 h.g14.c1602 b26 b69 (neg2 b79) b72
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b29 : ¬ v 29 := u8x1 (d20928 v h) b34 (neg2 b116) (neg2 b2) b80 (neg2 b17) b189 b25
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b66 : v 66 := u6x5 (d7588 v h) b25 b29 b80 b68 b78
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b106 : v 106 := u15x0 (d20932 v h) (neg2 b85) (neg2 b70) (neg2 b30) b72 b68 (neg2 b84) b3 b78 (neg2 b79) (neg2 b2) b42 b80 b189 b25
  have b35 : ¬ v 35 := u8x1 (d17607 v h) b29 b80 b68 b25 (neg2 b6) (neg2 b106) (neg2 b79)
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d15373 v h) (neg2 b106) (neg2 b2) b101 (neg2 b5)
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b8 : ¬ v 8 := u9x0 (d20933 v h) (neg2 b5) (neg2 b70) b68 b3 b110 b112 b189 (neg2 b6)
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b46 : v 46 := u5x2 h.g17.c2213 b42 (neg2 b85) b71 b72
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b27 : v 27 := u5x0 h.g38.c4834 b35 b168 b51 b59
  have b47 : ¬ v 47 := u4x3 h.g7.c642 (neg2 b38) (neg2 b39) (neg2 b46)
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b36 : ¬ v 36 := u4x0 h.g7.c636 (neg2 b38) (neg2 b44) (neg2 b46)
  have b83 : ¬ v 83 := u5x3 h.g16.c2008 b36 b77 b78 b80
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b15 : ¬ v 15 := u12x0 (d20934 v h) b148 (neg2 b44) b218 (neg2 b27) (neg2 b7) b254 (neg2 b5) (neg2 b85) b261 (neg2 b79) (neg2 b6)
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b16 : ¬ v 16 := u4x1 h.g3.c280 (neg2 b14) (neg2 b39) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g6.c531 (neg2 b30) (neg2 b38) (neg2 b40)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  exact u6x6 (d18435 v h) (neg2 b79) b15 b218 b184 b254 b32

theorem d20936 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u5x0 (d20901 v h) b80 (neg2 b17) b189 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : v 79 := u6x0 (d20905 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b78 : ¬ v 78 := u6x0 (d20917 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  have b3 : ¬ v 3 := u6x0 (d20924 v h) b78 (neg2 b41) b77 b80 (neg2 b17)
  have b116 : ¬ v 116 := u6x0 (d20935 v h) (neg2 b2) b80 (neg2 b17) b189 b25
  exact u3x3 (d17105 v h) b3 b116 b115

theorem d20937 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 106 ∨ v 3 ∨ ¬ v 26 ∨ v 33 ∨ v 2 ∨ v 42 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b27 : ¬ v 27 := u6x2 (d20831 v h) (neg2 b26) b153 (neg2 b34) b189 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b67 : v 67 := u7x0 (d18960 v h) (neg2 b34) b33 (neg2 b26) b68 b66 b25
  have b157 : v 157 := u11x7 (d18961 v h) (neg2 b34) b188 b33 (neg2 b26) b80 b68 b2 b3 b25 b101
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b79 : v 79 := u7x0 (d18720 v h) b80 (neg2 b5) (neg2 b6) b27 b77 (neg2 b70)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b29 : v 29 := u5x1 (d18730 v h) (neg2 b79) b66 b3 b25
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  have b71 : ¬ v 71 := u5x3 h.g10.c1096 b3 b10 (neg2 b70) b68
  have b46 : v 46 := u6x3 (d13329 v h) b3 b10 b42 b71 b2
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d20938 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 78 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u5x0 (d20936 v h) b80 (neg2 b17) b189 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b41 : v 41 := u5x0 (d20901 v h) b80 (neg2 b17) b189 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b27 : ¬ v 27 := u6x2 (d20831 v h) (neg2 b26) b153 (neg2 b34) b189 b25
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b116 : ¬ v 116 := u10x0 (d20937 v h) b106 b3 (neg2 b26) b33 b2 b42 b80 b189 b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b68 : v 68 := u7x3 (d20585 v h) (neg2 b34) b67 b66 (neg2 b17) (neg2 b26) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b5 : ¬ v 5 := u7x5 (d15290 v h) b80 (neg2 b8) b79 b77 b27 (neg2 b6)
  have b126 : ¬ v 126 := u3x0 h.g24.c3284 (neg2 b68) b5
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b19 : ¬ v 19 := u3x1 (d20431 v h) (neg2 b34) b5
  exact u10x10 (d16293 v h) b5 b19 b126 b162 b234 b198 b160 b196 b124 b106

theorem d20939 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u5x0 (d20936 v h) b80 (neg2 b17) b189 b25
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b41 : v 41 := u5x0 (d20901 v h) b80 (neg2 b17) b189 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b3 : v 3 := u6x0 (d20938 v h) (neg2 b78) b80 (neg2 b17) b189 b25
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b79 : v 79 := u7x0 (d19095 v h) b80 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b31 : ¬ v 31 := u4x1 h.g6.c516 (neg2 b26) (neg2 b34) (neg2 b39)
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b157 : v 157 := u6x3 (d18009 v h) b2 b156 b101 (neg2 b41) (neg2 b3)
  have b27 : ¬ v 27 := u6x2 (d20831 v h) (neg2 b26) b153 (neg2 b34) b189 b25
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b46 : v 46 := u9x2 (d18809 v h) b12 b230 b31 (neg2 b67) (neg2 b78) b2 b261 b313
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  exact u4x4 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45) (neg2 b46)

theorem d20940 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 39 ∨ v 68 ∨ v 3 ∨ ¬ v 70 ∨ v 189 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  exact u4x4 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35) (neg2 b39)

theorem d20941 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b41 : v 41 := u5x0 (d20901 v h) b80 (neg2 b17) b189 b25
  have b78 : ¬ v 78 := u5x0 (d20939 v h) b80 (neg2 b17) b189 b25
  have b3 : ¬ v 3 := u6x0 (d20924 v h) b78 (neg2 b41) b77 b80 (neg2 b17)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u5x0 (d20936 v h) b80 (neg2 b17) b189 b25
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b29 : v 29 := u5x0 (d18827 v h) b110 b66 b3 b25
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b27 : ¬ v 27 := u6x2 (d20831 v h) (neg2 b26) b153 (neg2 b34) b189 b25
  have b67 : v 67 := u7x0 (d18960 v h) (neg2 b34) b33 (neg2 b26) b68 b66 b25
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b47 : v 47 := u7x2 (d14934 v h) b78 b23 (neg2 b41) b80 b77 (neg2 b17)
  have b8 : ¬ v 8 := u9x0 (d20940 v h) (neg2 b7) (neg2 b9) (neg2 b39) b68 b3 (neg2 b70) b189 (neg2 b6)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b35 : ¬ v 35 := u4x2 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b39)
  have b43 : ¬ v 43 := u4x2 h.g3.c297 (neg2 b6) (neg2 b14) (neg2 b47)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  exact u8x8 (d20878 v h) b43 b35 (neg2 b5) b27 b78 (neg2 b70) b80 b25

theorem d20942 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 37 ∨ v 3 ∨ v 78 ∨ ¬ v 70 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b7 : v 7 := u9x0 (d20930 v h) (neg2 b8) (neg2 b70) b68 b3 b110 b112 b189 (neg2 b6)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  exact u4x4 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35) (neg2 b39)

theorem d20943 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 14 ∨ v 71 ∨ v 27 ∨ v 72 ∨ v 69 ∨ v 78 ∨ v 2 ∨ v 42 ∨ v 80 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b43 : ¬ v 43 := u7x4 (d15736 v h) b71 b2 (neg2 b5) b42 b72 b69
  exact u9x9 (d17666 v h) (neg2 b14) b77 b43 b35 (neg2 b5) b80 b78 b27 (neg2 b6)

theorem d20944 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b41 : v 41 := u5x0 (d20901 v h) b80 (neg2 b17) b189 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b2 : ¬ v 2 := u5x0 (d20936 v h) b80 (neg2 b17) b189 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b78 : ¬ v 78 := u5x0 (d20939 v h) b80 (neg2 b17) b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : ¬ v 3 := u6x0 (d20924 v h) b78 (neg2 b41) b77 b80 (neg2 b17)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b29 : v 29 := u5x0 (d18827 v h) b110 b66 b3 b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b26 : ¬ v 26 := u5x0 (d20941 v h) b80 (neg2 b17) b189 b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b37 : v 37 := u9x0 (d18821 v h) (neg2 b30) b72 (neg2 b84) (neg2 b29) b2 b189 b33 b153
  have b27 : ¬ v 27 := u5x1 (d19322 v h) (neg2 b30) b189 b153 (neg2 b29)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b8 : ¬ v 8 := u8x0 (d20942 v h) (neg2 b37) b3 b78 (neg2 b70) b80 b189 b25
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b45 : ¬ v 45 := u4x2 h.g6.c555 (neg2 b29) (neg2 b30) (neg2 b46)
  have b5 : ¬ v 5 := u11x0 (d20943 v h) (neg2 b14) b71 b27 b72 b69 b78 b2 b42 b80 b25
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d20945 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b26 : v 26 := u5x0 h.g14.c1609 b69 (neg2 b78) b71 (neg2 b80)
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b76 : v 76 := u8x7 (d20719 v h) b153 (neg2 b29) (neg2 b80) (neg2 b26) b189 (neg2 b78) (neg2 b2)
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b73 : v 73 := u5x1 h.g14.c1697 b27 (neg2 b78) b31 b32
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  exact u7x7 (d20551 v h) b31 b178 (neg2 b73) (neg2 b2) (neg2 b80) (neg2 b78) (neg2 b76)

theorem d20946 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 153 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b76 : v 76 := u8x7 (d20719 v h) b153 (neg2 b29) (neg2 b80) (neg2 b26) b189 (neg2 b78) (neg2 b2)
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b73 : v 73 := u5x1 h.g14.c1697 b27 (neg2 b78) b31 b32
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  exact u7x7 (d20551 v h) b31 b178 (neg2 b73) (neg2 b2) (neg2 b80) (neg2 b78) (neg2 b76)

theorem d20947 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 168 ∨ v 7 ∨ v 166 ∨ ¬ v 78 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  exact u5x5 (d17177 v h) b7 (neg2 b168) b167 b165 b166

theorem d20948 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 233 ∨ v 197 ∨ v 7 ∨ ¬ v 73 ∨ v 87 ∨ v 153 ∨ v 19 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b26 : ¬ v 26 := u7x0 (d20946 v h) b153 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b3 : v 3 := u6x0 (d20945 v h) (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b271 : ¬ v 271 := u3x0 (d12734 v h) b266 (neg2 b261)
  have b270 : v 270 := u4x3 (d17376 v h) b25 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b28 : v 28 := u6x0 (d20947 v h) (neg2 b168) b7 b166 (neg2 b78) (neg2 b80)
  have b37 : ¬ v 37 := u4x3 h.g6.c523 (neg2 b28) (neg2 b29) (neg2 b36)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  exact u3x3 (d20390 v h) (neg2 b21) (neg2 b2) (neg2 b9)

theorem d20949 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 41 ∨ v 153 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b26 : ¬ v 26 := u7x0 (d20946 v h) b153 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b3 : v 3 := u6x0 (d20945 v h) (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b74 : ¬ v 74 := u5x2 (d14912 v h) (neg2 b110) (neg2 b70) (neg2 b3) (neg2 b17)
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b16 : ¬ v 16 := u7x2 (d19613 v h) (neg2 b36) (neg2 b8) b189 b153 (neg2 b6) (neg2 b5)
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b184 : ¬ v 184 := u5x2 (d17212 v h) b16 (neg2 b69) b182 b183
  have b370 : ¬ v 370 := u2x0 h.g54.c7332 b184
  have b27 : v 27 := u13x0 (d20948 v h) b233 b197 b7 (neg2 b73) b87 b153 b19 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b168 : ¬ v 168 := u6x1 (d20947 v h) b28 b7 b166 (neg2 b78) (neg2 b80)
  have b12 : ¬ v 12 := u10x0 (d20445 v h) b9 b20 (neg2 b6) b7 b79 (neg2 b3) (neg2 b73) (neg2 b2) (neg2 b5)
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b212 : ¬ v 212 := u3x1 h.g46.c6517 (neg2 b271) b30
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  exact u6x6 (d17080 v h) (neg2 b248) b30 b371 b369 (neg2 b80) b370

theorem d20950 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 41 ∨ v 153 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b26 : ¬ v 26 := u7x0 (d20946 v h) b153 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b3 : v 3 := u6x0 (d20945 v h) (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b74 : ¬ v 74 := u3x1 h.g22.c3171 (neg2 b110) b20
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b10 : ¬ v 10 := u6x1 (d20927 v h) (neg2 b8) (neg2 b36) b153 b189 (neg2 b6)
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b136 : ¬ v 136 := u3x1 h.g45.c6434 (neg2 b261) b10
  have b27 : v 27 := u13x0 (d20948 v h) b233 b197 b7 (neg2 b73) b87 b153 b19 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b168 : ¬ v 168 := u6x1 (d20947 v h) b28 b7 b166 (neg2 b78) (neg2 b80)
  have b12 : ¬ v 12 := u10x0 (d20445 v h) b9 b20 (neg2 b6) b7 b79 (neg2 b3) (neg2 b73) (neg2 b2) (neg2 b5)
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b266 : v 266 := u3x1 (d12734 v h) (neg2 b271) (neg2 b261)
  have b212 : ¬ v 212 := u3x1 h.g46.c6517 (neg2 b271) b30
  have b202 : v 202 := u5x4 (d17232 v h) b89 b203 b201 (neg2 b204)
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b91 : v 91 := u2x1 h.g29.c3772 (neg2 b202)
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b54 : v 54 := u5x3 h.g42.c5673 b30 b132 b168 (neg2 b248)
  have b22 : v 22 := u6x1 (d16927 v h) (neg2 b248) (neg2 b73) b282 b283 b281
  have b50 : v 50 := u3x2 h.g23.c3248 (neg2 b120) (neg2 b91)
  exact u3x3 (d20396 v h) (neg2 b54) (neg2 b22) (neg2 b50)

theorem d20951 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 168 ∨ v 166 ∨ v 85 ∨ ¬ v 78 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  exact u5x5 (d17176 v h) b85 (neg2 b168) b167 b165 b166

theorem d20952 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 36 ∨ v 20 ∨ ¬ v 168 ∨ ¬ v 73 ∨ v 234 ∨ v 198 ∨ v 196 ∨ v 19 ∨ ¬ v 83 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  exact u5x5 h.g39.c5079 b20 b36 (neg2 b168) b199 b235

theorem d20953 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 28 ∨ ¬ v 168 ∨ ¬ v 73 ∨ v 234 ∨ v 198 ∨ v 196 ∨ ¬ v 5 ∨ v 8 ∨ v 158 ∨ v 190 ∨ v 229 ∨ v 193 ∨ v 26 ∨ v 153 ∨ v 19 ∨ ¬ v 2 ∨ ¬ v 83 ∨ ¬ v 29 ∨ ¬ v 78 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b9 : ¬ v 9 := u4x1 h.g0.c75 (neg2 b7) (neg2 b28) (neg2 b29)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b36 : ¬ v 36 := u4x2 h.g6.c523 (neg2 b28) (neg2 b29) (neg2 b37)
  have b35 : v 35 := u10x0 (d20952 v h) b36 b20 (neg2 b168) (neg2 b73) b234 b198 b196 b19 (neg2 b83)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  exact u5x5 h.g38.c4989 b8 b36 b158 b194 b230

theorem d20954 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 7 ∨ v 27 ∨ v 87 ∨ v 153 ∨ v 19 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b26 : ¬ v 26 := u7x0 (d20946 v h) b153 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  exact u13x13 (d20948 v h) b27 b233 b197 b7 (neg2 b73) b87 b153 b19 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25

theorem d20955 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 5 ∨ v 8 ∨ v 70 ∨ v 87 ∨ v 85 ∨ v 190 ∨ v 153 ∨ v 19 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b26 : ¬ v 26 := u7x0 (d20946 v h) b153 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b3 : v 3 := u6x0 (d20945 v h) (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b271 : ¬ v 271 := u3x0 (d12734 v h) b266 (neg2 b261)
  have b270 : v 270 := u4x3 (d17376 v h) b25 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b28 : v 28 := u6x0 (d20951 v h) (neg2 b168) b166 b85 (neg2 b78) (neg2 b80)
  have b7 : ¬ v 7 := u21x0 (d20953 v h) (neg2 b28) (neg2 b168) (neg2 b73) b234 b198 b196 (neg2 b5) b8 b158 b190 b229 b193 b26 b153 b19 (neg2 b2) (neg2 b83) (neg2 b29) (neg2 b78) b189
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b37 : ¬ v 37 := u4x3 h.g6.c523 (neg2 b28) (neg2 b29) (neg2 b36)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b35 : v 35 := u11x0 (d20954 v h) b7 b27 b87 b153 b19 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b72 : v 72 := u5x4 h.g16.c1900 b34 b37 b70 (neg2 b83)
  have b11 : v 11 := u4x3 (d7917 v h) b79 b7 (neg2 b68)
  have b12 : v 12 := u5x2 h.g12.c1265 b8 b10 b79 (neg2 b72)
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d20956 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 120 ∨ ¬ v 115 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b50 : v 50 := u3x2 h.g23.c3248 (neg2 b120) (neg2 b91)
  exact u3x3 (d20383 v h) (neg2 b49) (neg2 b17) (neg2 b50)

theorem d20957 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 194 ∨ v 210 ∨ v 202 ∨ v 8 ∨ v 70 ∨ v 87 ∨ v 85 ∨ v 190 ∨ v 89 ∨ v 153 ∨ v 19 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b26 : ¬ v 26 := u7x0 (d20946 v h) b153 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b3 : v 3 := u6x0 (d20945 v h) (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b27 : v 27 := u14x0 (d20955 v h) (neg2 b5) b8 b70 b87 b85 b190 b153 b19 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b248 : v 248 := u5x0 (d16978 v h) b315 (neg2 b78) b314 b313
  have b230 : ¬ v 230 := u6x1 (d16984 v h) b26 b315 (neg2 b78) b314 b313
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b168 : ¬ v 168 := u6x1 (d20951 v h) b28 b166 b85 (neg2 b78) (neg2 b80)
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  exact u5x5 h.g42.c5667 b30 b132 b168 b204 (neg2 b248)

theorem d20958 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 153 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b3 : v 3 := u6x0 (d20945 v h) (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u7x0 (d20946 v h) b153 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b70 : ¬ v 70 := u8x0 (d20949 v h) b41 b153 (neg2 b2) (neg2 b78) (neg2 b17) b189 b25
  have b8 : ¬ v 8 := u8x0 (d20950 v h) b41 b153 (neg2 b2) (neg2 b78) (neg2 b17) b189 b25
  have b91 : ¬ v 91 := u4x0 (d20956 v h) (neg2 b120) (neg2 b115) (neg2 b17)
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  have b202 : ¬ v 202 := u2x0 h.g29.c3772 b91
  have b210 : ¬ v 210 := u2x0 h.g29.c3822 b91
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b5 : ¬ v 5 := u17x0 (d20957 v h) b194 b210 b202 b8 b70 b87 b85 b190 b89 b153 b19 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b106 : v 106 := u3x1 (d17352 v h) b5 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  exact u11x11 (d18141 v h) b5 (neg2 b27) b197 b161 b67 (neg2 b35) b196 b160 (neg2 b6) (neg2 b106) (neg2 b3)

theorem d20959 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 35 ∨ v 7 ∨ ¬ v 73 ∨ v 160 ∨ v 43 ∨ v 153 ∨ v 19 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b87 : v 87 := u11x3 (d20954 v h) b35 b7 b27 b153 b19 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b266 : v 266 := u9x8 (d20483 v h) (neg2 b87) b126 b198 b19 b43 (neg2 b73) b124 b196
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d20960 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 203 ∨ v 239 ∨ v 201 ∨ v 237 ∨ v 7 ∨ v 44 ∨ v 42 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inl z))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b202 : ¬ v 202 := u3x0 h.g29.c3778 (neg2 b87) b44
  have b238 : ¬ v 238 := u3x0 h.g32.c4010 (neg2 b87) b44
  have b204 : ¬ v 204 := u5x3 (d17233 v h) b7 b203 b201 b202
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  exact u5x5 h.g36.c4546 b26 b132 b42 b204 b240

theorem d20961 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 153 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b3 : v 3 := u6x0 (d20945 v h) (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b41 : v 41 := u7x0 (d20958 v h) b153 (neg2 b2) (neg2 b78) (neg2 b17) b189 b25
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b26 : ¬ v 26 := u7x0 (d20946 v h) b153 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b74 : ¬ v 74 := u3x1 h.g22.c3171 (neg2 b110) b20
  have b86 : ¬ v 86 := u3x1 h.g22.c3173 (neg2 b110) b44
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b27 : v 27 := u13x0 (d20959 v h) b35 b7 (neg2 b73) b160 b43 b153 b19 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b87 : ¬ v 87 := u9x0 (d20960 v h) b203 b239 b201 b237 b7 b44 b42 b26
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b168 : ¬ v 168 := u5x1 (d17177 v h) b7 b167 b165 b166
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b91 : ¬ v 91 := u4x0 (d20956 v h) (neg2 b120) (neg2 b115) (neg2 b17)
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b202 : ¬ v 202 := u2x0 h.g29.c3772 b91
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  exact u5x5 (d17233 v h) b7 b203 b201 (neg2 b204) b202

theorem d20962 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 5 ∨ v 8 ∨ v 43 ∨ v 42 ∨ v 190 ∨ v 153 ∨ v 19 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b26 : ¬ v 26 := u7x0 (d20946 v h) b153 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b70 : ¬ v 70 := u3x1 h.g22.c3170 (neg2 b110) b8
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b3 : v 3 := u6x0 (d20945 v h) (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b87 : v 87 := u14x4 (d20955 v h) b27 (neg2 b5) b8 b70 b85 b190 b153 b19 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b266 : v 266 := u9x8 (d20483 v h) (neg2 b87) b126 b198 b19 b43 (neg2 b73) b124 b196
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b156 : v 156 := u6x3 (d16893 v h) b26 (neg2 b78) b157 (neg2 b158) b154
  exact u3x3 h.g25.c3479 (neg2 b156) (neg2 b83) b34

theorem d20963 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 203 ∨ v 239 ∨ v 201 ∨ v 237 ∨ v 20 ∨ ¬ v 73 ∨ ¬ v 37 ∨ v 10 ∨ v 8 ∨ v 42 ∨ v 190 ∨ v 229 ∨ v 193 ∨ v 121 ∨ v 26 ∨ ¬ v 83 ∨ ¬ v 78 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inl z))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b168 : ¬ v 168 := u5x2 h.g38.c4944 b8 b122 b194 b230
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b36 : ¬ v 36 := u4x0 h.g7.c635 (neg2 b37) (neg2 b44) (neg2 b45)
  have b202 : ¬ v 202 := u3x0 h.g29.c3777 (neg2 b83) b36
  have b238 : ¬ v 238 := u3x0 h.g32.c4009 (neg2 b83) b36
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b240 : ¬ v 240 := u6x2 (d17285 v h) b20 (neg2 b73) b239 b238 b237
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  exact u4x4 (d17376 v h) b25 b271 b272 b270

theorem d20964 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 73 ∨ ¬ v 37 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 8 ∨ v 42 ∨ v 190 ∨ v 154 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b87 : ¬ v 87 := u19x0 (d20963 v h) b203 b239 b201 b237 b20 (neg2 b73) (neg2 b37) b10 b8 b42 b190 b229 b193 b121 b26 (neg2 b83) (neg2 b78) b25
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b168 : ¬ v 168 := u6x1 (d20951 v h) b28 b166 b85 (neg2 b78) (neg2 b80)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b91 : ¬ v 91 := u4x0 (d20956 v h) (neg2 b120) (neg2 b115) (neg2 b17)
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b202 : ¬ v 202 := u2x0 h.g29.c3772 b91
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  exact u6x6 (d17237 v h) b8 (neg2 b69) b203 b201 (neg2 b204) b202

theorem d20965 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 203 ∨ v 239 ∨ v 201 ∨ v 237 ∨ v 7 ∨ ¬ v 73 ∨ ¬ v 37 ∨ v 10 ∨ v 8 ∨ ¬ v 41 ∨ v 190 ∨ v 229 ∨ v 193 ∨ v 121 ∨ v 26 ∨ ¬ v 83 ∨ ¬ v 78 ∨ ¬ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inl z))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b44 : v 44 := u9x6 (d20960 v h) (neg2 b87) b203 b239 b201 b237 b7 b42 b26
  have b20 : v 20 := u19x5 (d20963 v h) (neg2 b87) b203 b239 b201 b237 (neg2 b73) (neg2 b37) b10 b8 b42 b190 b229 b193 b121 b26 (neg2 b83) (neg2 b78) b25
  exact u4x4 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41) (neg2 b44)

theorem d20966 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 5 ∨ v 153 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b3 : v 3 := u6x0 (d20945 v h) (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u7x0 (d20946 v h) b153 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b41 : v 41 := u7x0 (d20958 v h) b153 (neg2 b2) (neg2 b78) (neg2 b17) b189 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b8 : ¬ v 8 := u7x0 (d20961 v h) b153 (neg2 b2) (neg2 b78) (neg2 b17) b189 b25
  have b27 : v 27 := u13x0 (d20962 v h) (neg2 b5) b8 b43 b42 b190 b153 b19 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b7 : ¬ v 7 := u15x0 (d20964 v h) (neg2 b73) (neg2 b37) (neg2 b27) (neg2 b5) b8 b42 b190 b154 b26 (neg2 b2) (neg2 b78) (neg2 b80) (neg2 b17) b25
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b87 : ¬ v 87 := u20x0 (d20965 v h) b203 b239 b201 b237 b7 (neg2 b73) (neg2 b37) b10 b8 (neg2 b41) b190 b229 b193 b121 b26 (neg2 b83) (neg2 b78) (neg2 b17) b25
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b168 : ¬ v 168 := u5x1 (d17177 v h) b7 b167 b165 b166
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b91 : ¬ v 91 := u4x0 (d20956 v h) (neg2 b120) (neg2 b115) (neg2 b17)
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b202 : ¬ v 202 := u2x0 h.g29.c3772 b91
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  exact u6x6 (d17237 v h) b8 (neg2 b69) b203 b201 (neg2 b204) b202

theorem d20967 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 153 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b26 : ¬ v 26 := u7x0 (d20946 v h) b153 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b8 : ¬ v 8 := u7x0 (d20961 v h) b153 (neg2 b2) (neg2 b78) (neg2 b17) b189 b25
  have b70 : ¬ v 70 := u3x1 h.g22.c3170 (neg2 b110) b8
  have b41 : v 41 := u7x0 (d20958 v h) b153 (neg2 b2) (neg2 b78) (neg2 b17) b189 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b3 : v 3 := u6x0 (d20945 v h) (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b27 : v 27 := u13x0 (d20962 v h) (neg2 b5) b8 b43 b42 b190 b153 b19 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b73 : ¬ v 73 := u8x0 (d20966 v h) (neg2 b5) b153 (neg2 b2) (neg2 b78) (neg2 b17) b189 b25
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b34 : ¬ v 34 := u5x1 (d20912 v h) (neg2 b20) b153 (neg2 b2) b189
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b122 : v 122 := u5x1 h.g38.c4953 b8 b44 b194 b230
  have b87 : ¬ v 87 := u9x0 (d20960 v h) b203 b239 b201 b237 b7 b44 b42 b26
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b91 : ¬ v 91 := u4x0 (d20956 v h) (neg2 b120) (neg2 b115) (neg2 b17)
  have b202 : ¬ v 202 := u2x0 h.g29.c3772 b91
  have b210 : ¬ v 210 := u2x0 h.g29.c3822 b91
  exact u17x17 (d20957 v h) (neg2 b5) b194 b210 b202 b8 b70 b87 b85 b190 b89 b153 b19 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25

theorem d20968 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b3 : v 3 := u6x0 (d20945 v h) (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b26 : ¬ v 26 := u7x0 (d20946 v h) b153 (neg2 b2) (neg2 b78) (neg2 b80) b189 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b5 : ¬ v 5 := u7x0 (d20967 v h) b153 (neg2 b2) (neg2 b78) (neg2 b17) b189 b25
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b106 : v 106 := u3x1 (d17352 v h) b5 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b34 : ¬ v 34 := u5x1 (d20912 v h) (neg2 b20) b153 (neg2 b2) b189
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  exact u5x5 h.g40.c5233 b10 b37 b158 b194 b230

theorem d20969 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b153 : v 153 := u6x0 (d20968 v h) (neg2 b2) (neg2 b78) (neg2 b17) b189 b25
  have b151 : v 151 := u5x4 (d17164 v h) b25 (neg2 b78) (neg2 b153) b152
  have b87 : v 87 := u2x1 h.g25.c3441 (neg2 b151)
  have b33 : v 33 := u3x2 h.g25.c3446 (neg2 b151) (neg2 b83)
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b22 : ¬ v 22 := u6x0 (d20577 v h) (neg2 b33) b189 (neg2 b41) (neg2 b2) (neg2 b17)
  have b24 : ¬ v 24 := u6x0 (d20720 v h) (neg2 b17) (neg2 b33) b189 (neg2 b41) (neg2 b2)
  have b20 : ¬ v 20 := u6x0 (d20739 v h) (neg2 b33) (neg2 b17) b189 (neg2 b41) (neg2 b2)
  exact u5x5 h.g13.c1456 b20 b77 b22 b79 b24

theorem d20970 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 10 ∨ ¬ v 9 ∨ v 42 ∨ ¬ v 68 ∨ v 2 ∨ ¬ v 115 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b156 : v 156 := u5x2 (d16887 v h) b86 b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b46 : v 46 := u6x3 (d13329 v h) b3 b10 b42 b71 b2
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b4 : ¬ v 4 := u4x2 (d19693 v h) (neg2 b68) b71 b2
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d20971 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ v 42 ∨ ¬ v 68 ∨ v 2 ∨ ¬ v 115 ∨ ¬ v 17 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b156 : v 156 := u5x2 (d16887 v h) b86 b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b3 : v 3 := u7x0 (d20970 v h) b10 (neg2 b9) b42 (neg2 b68) b2 (neg2 b115)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45) (neg2 b46)

theorem d20972 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b2 : ¬ v 2 := u5x0 (d20969 v h) (neg2 b78) (neg2 b17) b189 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b41 : v 41 := u7x2 (d20845 v h) (neg2 b78) (neg2 b17) (neg2 b80) (neg2 b34) b2 b25
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b68 : v 68 := u7x4 (d18960 v h) b67 (neg2 b34) b33 (neg2 b26) b66 b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b84 : ¬ v 84 := u5x4 h.g15.c1820 b33 b37 b66 (neg2 b83)
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b27 : ¬ v 27 := u6x2 (d20831 v h) (neg2 b26) b153 (neg2 b34) b189 b25
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b5 : ¬ v 5 := u8x0 (d20971 v h) (neg2 b9) b42 (neg2 b68) b2 (neg2 b115) (neg2 b17) (neg2 b6)
  have b19 : ¬ v 19 := u3x1 (d20431 v h) (neg2 b34) b5
  exact u10x10 (d16293 v h) b5 b19 b126 b162 b234 b198 b160 b196 b124 b106

theorem d20973 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 5 ∨ v 78 ∨ v 116 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : ¬ v 70 := u6x4 (d13014 v h) b78 b25 (neg2 b115) (neg2 b6) (neg2 b5)
  exact u2x2 (d12720 v h) b101 b70

theorem d20974 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 82 ∨ ¬ v 79 ∨ ¬ v 5 ∨ v 85 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 80 ∨ ¬ v 17 ∨ v 189 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b34 : ¬ v 34 := u6x1 (d19605 v h) (neg2 b29) (neg2 b26) (neg2 b2) b189 b153
  have b30 : ¬ v 30 := u6x3 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b2) b189
  have b101 : v 101 := u3x1 (d12727 v h) b34 (neg2 b82)
  have b11 : v 11 := u4x3 (d7686 v h) b30 (neg2 b79) (neg2 b80)
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b248 : ¬ v 248 := u5x2 (d17298 v h) b12 (neg2 b69) b246 b247
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d20975 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 41 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b78 : ¬ v 78 := u4x0 (d20972 v h) (neg2 b17) b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b3 : v 3 := u5x0 (d20973 v h) (neg2 b5) b78 b116 b25
  have b79 : v 79 := u6x0 (d20809 v h) (neg2 b17) b41 (neg2 b3) b78 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b26 : ¬ v 26 := u12x0 (d20974 v h) (neg2 b29) (neg2 b82) (neg2 b79) (neg2 b5) b85 (neg2 b2) b153 (neg2 b80) (neg2 b17) b189 (neg2 b6)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b101 : v 101 := u8x5 (d20593 v h) b41 (neg2 b17) b26 (neg2 b79) b78 (neg2 b3) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b111 : v 111 := u5x4 (d17898 v h) b110 (neg2 b5) (neg2 b101) (neg2 b6)
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b27 : ¬ v 27 := u6x3 (d17710 v h) (neg2 b29) (neg2 b35) (neg2 b5) b153 b189
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b163 : ¬ v 163 := u6x1 (d20767 v h) b27 b160 (neg2 b79) (neg2 b80) b85
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d20976 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 41 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u7x0 (d20975 v h) b41 (neg2 b2) b153 (neg2 b17) b189 b25
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b78 : ¬ v 78 := u4x0 (d20972 v h) (neg2 b17) b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b157 : v 157 := u8x1 (d20766 v h) b79 b116 b41 (neg2 b17) b78 (neg2 b2) b25
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b26 : v 26 := u3x2 h.g26.c3486 (neg2 b157) (neg2 b80)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b20 : ¬ v 20 := u8x2 (d20517 v h) (neg2 b26) b71 b79 b78 b41 b3 b25
  have b24 : v 24 := u5x4 h.g13.c1438 b20 b77 b78 b79
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b8 : v 8 := u5x0 h.g11.c1194 b77 b78 b79 b16
  have b10 : v 10 := u5x1 h.g10.c1095 b3 (neg2 b70) b67 b16
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b37 : v 37 := u7x0 (d19612 v h) b9 (neg2 b10) (neg2 b107) b188 b3 (neg2 b6)
  exact u4x4 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35) (neg2 b37)

theorem d20977 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u4x0 (d20972 v h) (neg2 b17) b189 b25
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b5 : ¬ v 5 := u7x0 (d20975 v h) b41 (neg2 b2) b153 (neg2 b17) b189 b25
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b3 : v 3 := u7x0 (d20976 v h) b41 (neg2 b2) b153 (neg2 b17) b189 b25
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b79 : v 79 := u6x0 (d20809 v h) (neg2 b17) b41 (neg2 b3) b78 b25
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b27 : v 27 := u5x3 (d18143 v h) (neg2 b80) (neg2 b79) b5 b19
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b26 : ¬ v 26 := u6x0 (d20629 v h) b189 b153 (neg2 b27) (neg2 b29) (neg2 b2)
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b101 : v 101 := u8x5 (d20593 v h) b41 (neg2 b17) b26 (neg2 b79) b78 (neg2 b3) b25
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b93 : v 93 := u4x0 (d17297 v h) (neg2 b248) b246 b247
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b58 : v 58 := u3x2 h.g22.c3101 (neg2 b101) (neg2 b93)
  exact u3x3 (d20381 v h) (neg2 b58) (neg2 b57) (neg2 b17)

theorem d20978 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 26 ∨ v 3 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b34 : ¬ v 34 := u8x0 (d18971 v h) b189 b67 (neg2 b80) (neg2 b26) (neg2 b2) b153 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d20972 v h) (neg2 b17) b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b41 : v 41 := u6x0 (d20977 v h) (neg2 b2) b153 (neg2 b17) b189 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b33 : ¬ v 33 := u7x1 (d20721 v h) (neg2 b17) b21 b189 b79 (neg2 b41) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b72 : ¬ v 72 := u6x1 (d17389 v h) b33 (neg2 b6) b3 b9 (neg2 b107)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  have b68 : v 68 := u5x4 h.g10.c1093 b3 b10 (neg2 b70) b67
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b7 : v 7 := u3x2 h.g22.c3185 (neg2 b112) (neg2 b68)
  have b40 : ¬ v 40 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b35)
  have b11 : v 11 := u4x2 (d14308 v h) b22 (neg2 b68) (neg2 b75)
  have b36 : v 36 := u5x0 h.g16.c2007 b77 b78 b79 b40
  exact u4x4 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36) (neg2 b38)

theorem d20979 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 70 ∨ ¬ v 35 ∨ v 79 ∨ v 5 ∨ v 78 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b36 : ¬ v 36 := u8x0 (d12429 v h) (neg2 b19) b5 b79 (neg2 b75) (neg2 b6) b78 b77
  have b40 : ¬ v 40 := u8x1 (d12431 v h) (neg2 b35) (neg2 b19) b79 (neg2 b6) (neg2 b70) b78 b77
  exact u5x5 h.g16.c2007 b36 b77 b78 b79 b40

theorem d20980 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 3 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u4x0 (d20972 v h) (neg2 b17) b189 b25
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b5 : ¬ v 5 := u5x1 (d20973 v h) b3 b78 b116 b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b19 : ¬ v 19 := u7x0 (d20979 v h) (neg2 b70) (neg2 b35) b79 b5 b78 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b106 : ¬ v 106 := u2x0 h.g56.c7478 (neg2 b107)
  have b41 : v 41 := u6x0 (d20977 v h) (neg2 b2) b153 (neg2 b17) b189 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b27 : ¬ v 27 := u8x6 (d17989 v h) (neg2 b26) b25 b67 b153 (neg2 b35) b189 (neg2 b2)
  have b34 : ¬ v 34 := u8x0 (d18971 v h) b189 b67 (neg2 b80) (neg2 b26) (neg2 b2) b153 b25
  have b29 : ¬ v 29 := u8x0 (d20978 v h) (neg2 b26) b3 (neg2 b2) b153 (neg2 b17) b189 b25
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b66 : v 66 := u5x2 h.g13.c1573 b25 b29 b67 (neg2 b80)
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b196 : ¬ v 196 := u3x0 h.g28.c3732 (neg2 b66) b5
  exact u10x10 (d16293 v h) b5 b19 b126 b162 b234 b198 b160 b196 b124 b106

theorem d20981 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 29 ∨ v 79 ∨ v 78 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : ¬ v 40 := u4x3 h.g6.c529 (neg2 b29) (neg2 b32) (neg2 b37)
  have b36 : ¬ v 36 := u4x2 h.g6.c523 (neg2 b28) (neg2 b29) (neg2 b37)
  exact u5x5 h.g16.c2007 b36 b77 b78 b79 b40

theorem d20982 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 3 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u7x0 (d20980 v h) b3 (neg2 b2) b153 (neg2 b17) b189 b25
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d20972 v h) (neg2 b17) b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b5 : ¬ v 5 := u5x1 (d20973 v h) b3 b78 b116 b25
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b19 : ¬ v 19 := u7x0 (d20979 v h) (neg2 b70) (neg2 b35) b79 b5 b78 b25
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b197 : ¬ v 197 := u5x0 (d16878 v h) (neg2 b107) b116 (neg2 b17) (neg2 b6)
  have b41 : v 41 := u6x0 (d20977 v h) (neg2 b2) b153 (neg2 b17) b189 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b27 : ¬ v 27 := u5x1 (d19322 v h) (neg2 b30) b189 b153 (neg2 b29)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b163 : ¬ v 163 := u5x1 (d17168 v h) b5 b161 b162 b160
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b196 : v 196 := u5x1 (d17224 v h) b5 (neg2 b199) b198 b197
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b272 : v 272 := u4x2 (d17376 v h) b25 b271 b270
  have b256 : v 256 := u5x0 (d17076 v h) b371 b369 (neg2 b80) b370
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b32 : v 32 := u3x2 h.g46.c6527 (neg2 b272) (neg2 b256)
  have b28 : v 28 := u6x1 (d17079 v h) (neg2 b240) b371 b369 (neg2 b80) b370
  have b37 : ¬ v 37 := u7x0 (d20981 v h) (neg2 b28) (neg2 b32) (neg2 b29) b79 b78 b77
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b21 : ¬ v 21 := u3x0 (d20390 v h) (neg2 b2) (neg2 b9)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  exact u5x5 h.g41.c5320 b21 b37 b163 b53 b235

theorem d20983 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 196 ∨ v 124 ∨ v 19 ∨ v 106 ∨ v 160 ∨ v 5 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  exact u10x10 (d16293 v h) b5 b19 b126 b162 b234 b198 b160 b196 b124 b106

theorem d20984 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 22 ∨ v 38 ∨ v 196 ∨ v 233 ∨ v 161 ∨ v 197 ∨ v 160 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  exact u11x11 (d12851 v h) b5 b233 b196 b22 b197 b161 b198 b234 b162 b160 b38

theorem d20985 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u6x0 (d20977 v h) (neg2 b2) b153 (neg2 b17) b189 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b78 : ¬ v 78 := u4x0 (d20972 v h) (neg2 b17) b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b5 : ¬ v 5 := u5x1 (d20973 v h) b3 b78 b116 b25
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b106 : ¬ v 106 := u2x0 h.g56.c7478 (neg2 b107)
  have b197 : ¬ v 197 := u5x0 (d16878 v h) (neg2 b107) b116 (neg2 b17) (neg2 b6)
  have b19 : ¬ v 19 := u7x0 (d20979 v h) (neg2 b70) (neg2 b35) b79 b5 b78 b25
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b26 : ¬ v 26 := u7x0 (d20980 v h) b3 (neg2 b2) b153 (neg2 b17) b189 b25
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b29 : ¬ v 29 := u7x0 (d20982 v h) b3 (neg2 b2) b153 (neg2 b17) b189 b25
  have b66 : v 66 := u5x2 h.g13.c1573 b25 b29 b67 (neg2 b80)
  have b124 : ¬ v 124 := u3x0 h.g23.c3268 (neg2 b66) b5
  have b196 : ¬ v 196 := u3x0 h.g28.c3732 (neg2 b66) b5
  have b27 : v 27 := u8x0 (d20983 v h) b196 b124 b19 b106 b160 b5 (neg2 b80)
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  have b11 : v 11 := u4x0 (d19538 v h) b38 b189 b153
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b68 : ¬ v 68 := u9x0 (d20984 v h) b22 b38 b196 b233 b161 b197 b160 b5
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b33 : v 33 := u5x0 h.g15.c1837 b37 b38 (neg2 b83) b68
  have b21 : ¬ v 21 := u3x0 (d20390 v h) (neg2 b2) (neg2 b9)
  exact u7x7 (d20721 v h) (neg2 b17) (neg2 b33) b21 b189 b79 (neg2 b41) (neg2 b2)

theorem d20986 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 82 ∨ ¬ v 79 ∨ v 42 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 80 ∨ ¬ v 17 ∨ v 189 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b34 : ¬ v 34 := u6x1 (d19605 v h) (neg2 b29) (neg2 b26) (neg2 b2) b189 b153
  have b85 : v 85 := u12x5 (d20974 v h) (neg2 b26) (neg2 b29) (neg2 b82) (neg2 b79) (neg2 b5) (neg2 b2) b153 (neg2 b80) (neg2 b17) b189 (neg2 b6)
  have b101 : v 101 := u3x1 (d12727 v h) b34 (neg2 b82)
  exact u3x3 h.g22.c3099 (neg2 b101) (neg2 b85) b42

theorem d20987 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 107 ∨ v 26 ∨ ¬ v 5 ∨ v 43 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b33 : ¬ v 33 := u6x1 (d17513 v h) (neg2 b6) b153 b189 (neg2 b70) (neg2 b3)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b154 : v 154 := u10x6 (d19316 v h) b33 b189 (neg2 b2) (neg2 b34) (neg2 b79) (neg2 b80) b26 b25 (neg2 b70)
  have b106 : ¬ v 106 := u3x0 h.g22.c3139 (neg2 b82) b35
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  exact u4x4 (d17358 v h) b106 b107 (neg2 b85) b43

theorem d20988 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 5 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b41 : v 41 := u6x0 (d20977 v h) (neg2 b2) b153 (neg2 b17) b189 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d20972 v h) (neg2 b17) b189 b25
  have b3 : v 3 := u6x0 (d20985 v h) (neg2 b2) b153 (neg2 b17) b189 b25
  have b79 : v 79 := u6x0 (d20812 v h) (neg2 b17) (neg2 b41) (neg2 b3) b78 b77
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b26 : ¬ v 26 := u12x0 (d20986 v h) (neg2 b5) (neg2 b29) (neg2 b82) (neg2 b79) b42 (neg2 b2) b153 (neg2 b80) (neg2 b17) b189 (neg2 b6)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b101 : v 101 := u12x0 (d20987 v h) b107 b26 (neg2 b5) b43 (neg2 b79) (neg2 b3) (neg2 b2) b153 (neg2 b80) b189 b25
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d20989 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d20972 v h) (neg2 b17) b189 b25
  have b41 : v 41 := u6x0 (d20977 v h) (neg2 b2) b153 (neg2 b17) b189 b25
  have b3 : v 3 := u6x0 (d20985 v h) (neg2 b2) b153 (neg2 b17) b189 b25
  have b79 : v 79 := u6x0 (d20812 v h) (neg2 b17) (neg2 b41) (neg2 b3) b78 b77
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b26 : ¬ v 26 := u12x0 (d20986 v h) (neg2 b5) (neg2 b29) (neg2 b82) (neg2 b79) b42 (neg2 b2) b153 (neg2 b80) (neg2 b17) b189 (neg2 b6)
  have b27 : v 27 := u7x0 (d20988 v h) (neg2 b5) (neg2 b2) b153 (neg2 b17) b189 b25
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b11 : v 11 := u4x3 (d7686 v h) b30 (neg2 b79) (neg2 b80)
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b69 : v 69 := u5x1 h.g14.c1621 b26 b30 (neg2 b79) (neg2 b80)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b140 : ¬ v 140 := u5x2 (d17139 v h) b12 (neg2 b69) b139 b138
  have b212 : ¬ v 212 := u5x2 (d17251 v h) b12 (neg2 b69) b211 b210
  have b176 : ¬ v 176 := u5x2 (d17195 v h) b12 (neg2 b69) b175 b174
  have b248 : ¬ v 248 := u5x2 (d17298 v h) b12 (neg2 b69) b246 b247
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d20990 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 153 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u4x0 (d20972 v h) (neg2 b17) b189 b25
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b41 : v 41 := u6x0 (d20977 v h) (neg2 b2) b153 (neg2 b17) b189 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b3 : v 3 := u6x0 (d20985 v h) (neg2 b2) b153 (neg2 b17) b189 b25
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b79 : v 79 := u6x0 (d20812 v h) (neg2 b17) (neg2 b41) (neg2 b3) b78 b77
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b5 : ¬ v 5 := u6x0 (d20989 v h) (neg2 b2) b153 (neg2 b17) b189 b25
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b27 : v 27 := u5x3 (d18143 v h) (neg2 b80) (neg2 b79) b5 b19
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b26 : ¬ v 26 := u6x0 (d20629 v h) b189 b153 (neg2 b27) (neg2 b29) (neg2 b2)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b69 : v 69 := u5x1 h.g14.c1621 b26 b30 (neg2 b79) (neg2 b80)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b70 : ¬ v 70 := u7x5 (d16747 v h) b4 (neg2 b69) b26 (neg2 b80) (neg2 b79) b118
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b93 : v 93 := u4x0 (d17297 v h) (neg2 b248) b246 b247
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b58 : v 58 := u3x2 h.g22.c3101 (neg2 b101) (neg2 b93)
  exact u3x3 (d20381 v h) (neg2 b58) (neg2 b57) (neg2 b17)

theorem d20991 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 34 ∨ v 2 ∨ v 78 ∨ ¬ v 80 ∨ ¬ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b41 : v 41 := u7x2 (d20846 v h) b3 (neg2 b17) (neg2 b80) (neg2 b34) b2 b25
  have b5 : ¬ v 5 := u5x1 (d20973 v h) b3 b78 b116 b25
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b19 : ¬ v 19 := u3x1 (d20431 v h) (neg2 b34) b5
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b156 : v 156 := u6x1 (d18890 v h) (neg2 b68) b71 b2 b3 (neg2 b70)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b197 : ¬ v 197 := u5x0 (d16878 v h) (neg2 b107) b116 (neg2 b17) (neg2 b6)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b163 : ¬ v 163 := u5x1 (d17168 v h) b5 b161 b162 b160
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b196 : v 196 := u5x1 (d17224 v h) b5 (neg2 b199) b198 b197
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b256 : v 256 := u4x0 (d17055 v h) (neg2 b68) b359 b358
  have b74 : ¬ v 74 := u3x1 h.g28.c3734 (neg2 b196) b19
  have b9 : v 9 := u5x1 (d17059 v h) (neg2 b244) (neg2 b68) b359 b358
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b13 : v 13 := u4x1 (d7878 v h) b74 b5 (neg2 b68)
  have b10 : v 10 := u7x1 (d20970 v h) b3 (neg2 b9) b42 (neg2 b68) b2 (neg2 b115)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  exact u7x7 (d13516 v h) b194 b230 b14 b16 (neg2 b13) (neg2 b15) b122

theorem d20994 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 163 ∨ v 233 ∨ v 197 ∨ v 234 ∨ v 198 ∨ v 37 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 19 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b53 : v 53 := u5x3 h.g41.c5320 b21 b37 b163 b235
  have b199 : v 199 := u5x3 h.g40.c5314 b21 b37 b163 b235
  have b50 : ¬ v 50 := u4x2 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b53)
  have b196 : v 196 := u6x2 (d17229 v h) b19 (neg2 b73) (neg2 b199) b198 b197
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  exact u2x2 h.g28.c3731 (neg2 b196) b90

theorem d20995 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 29 ∨ ¬ v 26 ∨ ¬ v 34 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b38 : ¬ v 38 := u4x3 h.g6.c515 (neg2 b26) (neg2 b30) (neg2 b34)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  exact u4x4 (d19538 v h) b11 b38 b189 b153

theorem d20996 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b78 : ¬ v 78 := u4x0 (d20972 v h) (neg2 b17) b189 b25
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b2 : ¬ v 2 := u5x0 (d20990 v h) b153 (neg2 b17) b189 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u7x0 (d20991 v h) (neg2 b34) b2 b78 (neg2 b80) (neg2 b17) b25
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b79 : v 79 := u6x1 (d20589 v h) (neg2 b17) b78 (neg2 b70) (neg2 b3) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b26 : v 26 := u7x5 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 (neg2 b79) b154
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b27 : ¬ v 27 := u6x2 (d20831 v h) (neg2 b26) b153 (neg2 b34) b189 b25
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b30 : ¬ v 30 := u6x0 (d20995 v h) (neg2 b29) (neg2 b26) (neg2 b34) b153 b189
  have b73 : v 73 := u5x1 h.g14.c1702 b27 b30 (neg2 b79) (neg2 b80)
  have b163 : v 163 := u11x1 (d20994 v h) (neg2 b73) b233 b197 b234 b198 b37 (neg2 b29) (neg2 b26) b19 b101
  have b160 : v 160 := u6x5 (d17173 v h) b19 (neg2 b73) (neg2 b163) b161 b162
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : v 41 := u4x2 (d17108 v h) b116 b115 (neg2 b86)
  exact u3x3 (d20384 v h) (neg2 b42) (neg2 b41) (neg2 b17)

theorem d20997 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr z))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : v 80 := u4x0 (d20944 v h) (neg2 b17) b189 b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b78 : ¬ v 78 := u4x0 (d20972 v h) (neg2 b17) b189 b25
  have b153 : v 153 := u4x0 (d20996 v h) (neg2 b17) b189 b25
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b41 : v 41 := u6x0 (d20811 v h) b116 b152 (neg2 b153) b78 b25
  have b2 : ¬ v 2 := u7x5 (d20813 v h) (neg2 b17) (neg2 b80) (neg2 b153) b189 b78 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b79 : v 79 := u6x0 (d20812 v h) (neg2 b17) (neg2 b41) (neg2 b3) b78 b77
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  exact u4x4 (d17160 v h) b86 (neg2 b153) b152 b151

theorem d20998 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 78 ∨ v 153 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u6x3 (d20629 v h) (neg2 b26) b189 b153 (neg2 b29) (neg2 b2)
  have b76 : v 76 := u8x7 (d20672 v h) (neg2 b29) b153 (neg2 b26) b73 b189 (neg2 b78) (neg2 b2)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  exact u5x5 (d20573 v h) b17 (neg2 b78) b106 (neg2 b76) b25

theorem d20999 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 78 ∨ v 3 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b29 : ¬ v 29 := u7x0 (d20998 v h) (neg2 b2) (neg2 b26) (neg2 b78) b153 b189 b25
  have b79 : ¬ v 79 := u4x2 (d19084 v h) (neg2 b78) b29 b25
  have b5 : ¬ v 5 := u7x0 (d20903 v h) (neg2 b70) (neg2 b26) b79 (neg2 b2) b80 b25
  have b68 : v 68 := u7x0 (d20904 v h) b3 b79 (neg2 b2) b80 b189 b25
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b107 : ¬ v 107 := u6x0 (d20799 v h) b116 b17 b153 b189 (neg2 b2)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b106 : v 106 := u3x1 (d17352 v h) b5 b107
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  exact u8x8 (d17989 v h) (neg2 b26) b25 b67 b153 (neg2 b35) b189 (neg2 b27) (neg2 b2)

theorem d21000 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 3 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b2 : ¬ v 2 := u6x0 (d20999 v h) (neg2 b78) b3 b80 b189 b25
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b27 : ¬ v 27 := u6x2 (d20831 v h) (neg2 b26) b153 (neg2 b34) b189 b25
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b76 : ¬ v 76 := u5x3 (d20573 v h) b17 (neg2 b78) b106 b25
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u5x3 h.g14.c1689 b27 b73 (neg2 b78) b76
  have b31 : v 31 := u5x3 h.g14.c1695 b27 b73 (neg2 b78) b76
  have b5 : ¬ v 5 := u6x4 (d15295 v h) b80 (neg2 b107) b77 b27 (neg2 b6)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b32 : ¬ v 32 := u6x1 (d20539 v h) (neg2 b31) (neg2 b34) b189 (neg2 b26) b153
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1583 b25 (neg2 b78) b67 b32
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  exact u5x5 (d12678 v h) b17 b21 b68 b66 b106

theorem d21001 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 76 ∨ ¬ v 79 ∨ v 153 ∨ v 73 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u6x3 (d20629 v h) (neg2 b26) b189 b153 (neg2 b29) (neg2 b2)
  have b30 : ¬ v 30 := u6x3 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b2) b189
  exact u5x5 h.g14.c1701 b27 b73 b30 (neg2 b79) b76

theorem d21002 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 2 ∨ v 3 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u5x0 (d21000 v h) b3 b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b29 : ¬ v 29 := u8x0 (d21001 v h) (neg2 b26) (neg2 b2) b76 (neg2 b79) b153 b73 b189
  have b30 : v 30 := u5x2 h.g14.c1593 b25 b29 (neg2 b79) b68
  have b66 : v 66 := u5x2 (d18730 v h) (neg2 b79) b29 b3 b25
  have b27 : ¬ v 27 := u6x0 (d20922 v h) (neg2 b30) b153 (neg2 b26) (neg2 b2) b189
  have b106 : v 106 := u9x1 (d20921 v h) b27 b72 b3 b78 (neg2 b79) (neg2 b2) b80 b25
  have b35 : ¬ v 35 := u8x1 (d17607 v h) b29 b80 b68 b25 (neg2 b6) (neg2 b106) (neg2 b79)
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b43 : v 43 := u8x0 (d20878 v h) b35 (neg2 b5) b27 b78 (neg2 b70) b80 b25
  have b8 : ¬ v 8 := u9x0 (d20933 v h) (neg2 b5) (neg2 b70) b68 b3 b110 b112 b189 (neg2 b6)
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b51 : ¬ v 51 := u7x0 (d10878 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  exact u5x5 h.g38.c4834 b27 b35 b168 b51 b59

theorem d21003 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 27 ∨ ¬ v 2 ∨ v 3 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u5x0 (d21000 v h) b3 b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b43 : v 43 := u8x0 (d20878 v h) b35 (neg2 b5) b27 b78 (neg2 b70) b80 b25
  have b8 : ¬ v 8 := u9x0 (d20933 v h) (neg2 b5) (neg2 b70) b68 b3 b110 b112 b189 (neg2 b6)
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b51 : ¬ v 51 := u7x0 (d10878 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  exact u5x5 h.g38.c4834 b27 b35 b168 b51 b59

theorem d21004 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 156 ∨ v 157 ∨ ¬ v 2 ∨ v 68 ∨ v 78 ∨ v 3 ∨ v 80 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b67 : v 67 := u7x3 (d19020 v h) b41 b68 b156 b157 b3 b101
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  exact u10x10 (d19017 v h) b154 b156 (neg2 b7) b80 b78 (neg2 b2) b157 (neg2 b158) b77 b101

theorem d21005 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 3 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u5x0 (d21000 v h) b3 b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u6x0 (d21002 v h) (neg2 b2) b3 b80 b189 b25
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d20929 v h) b153 b78 (neg2 b2) b80 b189
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : ¬ v 8 := u8x0 (d20942 v h) (neg2 b37) b3 b78 (neg2 b70) b80 b189 b25
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  exact u5x5 h.g15.c1861 b34 b69 b38 b71 b72

theorem d21006 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 2 ∨ v 3 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u5x0 (d21000 v h) b3 b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u6x0 (d21002 v h) (neg2 b2) b3 b80 b189 b25
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b27 : ¬ v 27 := u5x1 (d19322 v h) (neg2 b30) b189 b153 (neg2 b29)
  have b106 : v 106 := u9x1 (d20921 v h) b27 b72 b3 b78 (neg2 b79) (neg2 b2) b80 b25
  have b5 : ¬ v 5 := u7x0 (d21003 v h) b27 (neg2 b2) b3 b80 b189 b25
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b37 : ¬ v 37 := u7x0 (d21005 v h) (neg2 b29) (neg2 b2) b3 b80 b189 b25
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b21 : ¬ v 21 := u3x0 (d20390 v h) (neg2 b2) (neg2 b9)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b67 : v 67 := u5x3 h.g12.c1328 b17 b21 b66 b68
  exact u4x4 (d7892 v h) b76 (neg2 b67) b11 b5

theorem d21007 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 2 ∨ v 3 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u5x0 (d21000 v h) b3 b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b29 : ¬ v 29 := u6x0 (d21006 v h) (neg2 b2) b3 b80 b189 b25
  have b66 : v 66 := u5x2 (d18730 v h) (neg2 b79) b29 b3 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b106 : v 106 := u9x1 (d20921 v h) b27 b72 b3 b78 (neg2 b79) (neg2 b2) b80 b25
  have b5 : ¬ v 5 := u7x0 (d21003 v h) b27 (neg2 b2) b3 b80 b189 b25
  exact u3x3 h.g22.c3136 (neg2 b106) (neg2 b66) b5

theorem d21008 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 2 ∨ v 3 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u6x0 (d21007 v h) (neg2 b2) b3 b80 b189 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u5x0 (d21000 v h) b3 b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u6x0 (d21002 v h) (neg2 b2) b3 b80 b189 b25
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b8 : ¬ v 8 := u9x0 (d20933 v h) (neg2 b5) (neg2 b70) b68 b3 b110 b112 b189 (neg2 b6)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b54 : v 54 := u5x2 h.g19.c2592 b51 b73 b75 b76
  have b63 : ¬ v 63 := u4x3 h.g8.c698 (neg2 b38) (neg2 b39) (neg2 b62)
  have b55 : ¬ v 55 := u4x3 h.g8.c670 (neg2 b38) (neg2 b39) (neg2 b54)
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  have b52 : v 52 := u5x0 h.g20.c2661 b77 b78 b55 b80
  exact u4x4 h.g9.c776 (neg2 b52) (neg2 b54) (neg2 b60) (neg2 b62)

theorem d21009 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 3 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u5x0 (d21000 v h) b3 b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d20929 v h) b153 b78 (neg2 b2) b80 b189
  have b26 : ¬ v 26 := u6x0 (d21002 v h) (neg2 b2) b3 b80 b189 b25
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b29 : ¬ v 29 := u6x0 (d21006 v h) (neg2 b2) b3 b80 b189 b25
  have b66 : v 66 := u5x2 (d18730 v h) (neg2 b79) b29 b3 b25
  have b27 : v 27 := u6x0 (d21007 v h) (neg2 b2) b3 b80 b189 b25
  have b5 : ¬ v 5 := u6x0 (d21008 v h) (neg2 b2) b3 b80 b189 b25
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  have b8 : ¬ v 8 := u10x0 (d20931 v h) b106 (neg2 b70) b68 b3 b78 (neg2 b2) b80 b189 b25
  have b71 : v 71 := u5x3 h.g15.c1861 b34 b69 b38 b72
  exact u5x5 h.g11.c1195 b8 b77 b78 (neg2 b71) b80

theorem d21010 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 27 ∨ v 3 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u5x0 (d21000 v h) b3 b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b8 : ¬ v 8 := u9x0 (d20933 v h) (neg2 b5) (neg2 b70) b68 b3 b110 b112 b189 (neg2 b6)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  exact u5x5 h.g38.c4834 b27 b35 b168 b51 b59

theorem d21011 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 35 ∨ v 3 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u5x0 (d21000 v h) b3 b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b37 : ¬ v 37 := u8x1 (d20942 v h) (neg2 b8) b3 b78 (neg2 b70) b80 b189 b25
  have b7 : v 7 := u9x0 (d20930 v h) (neg2 b8) (neg2 b70) b68 b3 b110 b112 b189 (neg2 b6)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  exact u9x9 (d20940 v h) (neg2 b8) (neg2 b7) (neg2 b9) (neg2 b39) b68 b3 (neg2 b70) b189 (neg2 b6)

theorem d21012 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 36 ∨ ¬ v 34 ∨ v 78 ∨ v 80 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : ¬ v 20 := u3x1 (d20414 v h) (neg2 b36) (neg2 b34)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b47 : ¬ v 47 := u3x1 (d20388 v h) (neg2 b42) (neg2 b23)
  have b44 : ¬ v 44 := u4x3 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b42)
  exact u5x5 h.g18.c2336 b44 b77 b78 b47 b80

theorem d21013 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 3 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u5x0 (d21000 v h) b3 b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b2 : ¬ v 2 := u5x0 (d21009 v h) b3 b80 b189 b25
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b29 : v 29 := u5x0 (d18827 v h) b110 b66 b3 b25
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b5 : ¬ v 5 := u6x0 (d21010 v h) b27 b3 b80 b189 b25
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b8 : ¬ v 8 := u6x0 (d21011 v h) (neg2 b35) b3 b80 b189 b25
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b39 : ¬ v 39 := u4x3 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35)
  have b9 : ¬ v 9 := u4x0 h.g0.c79 (neg2 b11) (neg2 b29) (neg2 b30)
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  have b13 : v 13 := u4x0 (d19536 v h) b39 b189 b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b67 : v 67 := u5x3 h.g10.c1093 b3 b10 (neg2 b70) b68
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b42 : ¬ v 42 := u6x0 (d21012 v h) (neg2 b36) (neg2 b34) b78 b80 b77
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b47 : ¬ v 47 := u4x3 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46)
  have b44 : ¬ v 44 := u4x2 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b46)
  exact u5x5 h.g18.c2336 b44 b77 b78 b47 b80

theorem d21014 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b78 : ¬ v 78 := u5x0 (d21000 v h) b3 b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b2 : ¬ v 2 := u5x0 (d21009 v h) b3 b80 b189 b25
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b29 : v 29 := u5x0 (d18827 v h) b110 b66 b3 b25
  have b27 : v 27 := u5x0 (d21013 v h) b3 b80 b189 b25
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b26 : ¬ v 26 := u6x0 (d20831 v h) b153 (neg2 b27) (neg2 b34) b189 b25
  exact u5x5 h.g14.c1620 b26 b69 b30 (neg2 b79) b72

theorem d21015 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 153 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b5 : ¬ v 5 := u6x4 (d15295 v h) b80 (neg2 b107) b77 b27 (neg2 b6)
  have b116 : v 116 := u6x1 (d20799 v h) (neg2 b107) b17 b153 b189 (neg2 b2)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b29 : ¬ v 29 := u7x0 (d20998 v h) (neg2 b2) (neg2 b26) (neg2 b78) b153 b189 b25
  exact u5x5 h.g14.c1581 b25 b29 (neg2 b78) b67 b68

theorem d21016 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 74 ∨ v 26 ∨ ¬ v 2 ∨ v 80 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : ¬ v 20 := u6x2 (d20678 v h) b80 b26 b79 (neg2 b2) b77
  exact u5x5 h.g13.c1445 b20 b77 (neg2 b74) b79 b80

theorem d21021 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 110 ∨ v 158 ∨ v 230 ∨ v 194 ∨ ¬ v 5 ∨ v 68 ∨ ¬ v 74 ∨ ¬ v 69 ∨ ¬ v 29 ∨ ¬ v 27 ∨ v 153 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b12 : v 12 := u14x9 (d16676 v h) (neg2 b29) (neg2 b21) b194 b230 b158 (neg2 b27) b189 b153 (neg2 b69) (neg2 b74) b80 (neg2 b6) b77
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  exact u4x4 (d19538 v h) b11 b38 b189 b153

theorem d21024 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 115 ∨ ¬ v 74 ∨ v 153 ∨ ¬ v 2 ∨ v 17 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : ¬ v 21 := u5x4 (d20428 v h) (neg2 b34) (neg2 b2) b153 b189
  have b23 : ¬ v 23 := u5x0 (d20736 v h) (neg2 b34) b153 b189 (neg2 b2)
  exact u5x5 (d20796 v h) (neg2 b74) b23 b21 b115 b17

theorem d21025 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 66 ∨ ¬ v 74 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b7 : v 7 := u3x2 h.g22.c3169 (neg2 b110) (neg2 b66)
  exact u3x3 (d20413 v h) (neg2 b7) (neg2 b20) (neg2 b2)

theorem d21027 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 115 ∨ ¬ v 74 ∨ v 153 ∨ ¬ v 2 ∨ v 17 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b21 : ¬ v 21 := u5x0 (d20685 v h) (neg2 b20) b153 b189 (neg2 b2)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b23 : v 23 := u5x1 (d20796 v h) (neg2 b74) b21 b115 b17
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b39 : ¬ v 39 := u4x3 h.g5.c413 (neg2 b20) (neg2 b23) (neg2 b36)
  exact u4x4 (d19536 v h) b13 b39 b189 b153

theorem d21028 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 29 ∨ v 153 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b26 : ¬ v 26 := u7x2 (d20998 v h) (neg2 b29) (neg2 b2) (neg2 b78) b153 b189 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : v 79 := u6x0 (d21016 v h) (neg2 b74) b26 (neg2 b2) b80 b77
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b20 : ¬ v 20 := u7x0 (d21027 v h) b115 (neg2 b74) b153 (neg2 b2) b17 b189
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b3 : v 3 := u4x0 (d21014 v h) b80 b189 b25
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b34 : ¬ v 34 := u7x0 (d21024 v h) b115 (neg2 b74) b153 (neg2 b2) b17 b189
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b27 : v 27 := u7x0 (d21015 v h) b153 (neg2 b2) (neg2 b78) b80 b189 b25
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b8 : ¬ v 8 := u15x0 (d21021 v h) b110 b158 b230 b194 (neg2 b5) b68 (neg2 b74) (neg2 b69) (neg2 b29) (neg2 b27) b153 b80 b189 b25
  have b21 : ¬ v 21 := u4x0 h.g5.c416 (neg2 b23) (neg2 b37) (neg2 b39)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b279 : ¬ v 279 := u3x0 h.g46.c6582 (neg2 b204) b8
  have b280 : v 280 := u5x4 (d16915 v h) b172 b279 (neg2 b69) b277
  have b244 : ¬ v 244 := u6x0 (d16976 v h) b21 b310 (neg2 b74) b311 b309
  exact u2x2 h.g46.c6586 (neg2 b280) b244

theorem d21029 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 153 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : v 27 := u7x0 (d21015 v h) b153 (neg2 b2) (neg2 b78) b80 b189 b25
  have b3 : v 3 := u4x0 (d21014 v h) b80 b189 b25
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b26 : ¬ v 26 := u7x2 (d20998 v h) (neg2 b29) (neg2 b2) (neg2 b78) b153 b189 b25
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b79 : v 79 := u6x0 (d21016 v h) (neg2 b74) b26 (neg2 b2) b80 b77
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b34 : ¬ v 34 := u7x0 (d21024 v h) b115 (neg2 b74) b153 (neg2 b2) b17 b189
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b20 : ¬ v 20 := u7x0 (d21027 v h) b115 (neg2 b74) b153 (neg2 b2) b17 b189
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b5 : ¬ v 5 := u8x0 (d21028 v h) (neg2 b29) b153 (neg2 b2) (neg2 b78) b80 b189 b25
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d21030 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 79 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 80 ∨ v 73 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b74 : ¬ v 74 := u6x1 (d21016 v h) b79 b26 (neg2 b2) b80 b77
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  exact u3x3 (d17353 v h) b73 b106 b107

theorem d21031 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : v 27 := u7x0 (d21015 v h) b153 (neg2 b2) (neg2 b78) b80 b189 b25
  have b29 : ¬ v 29 := u7x0 (d21029 v h) b153 (neg2 b2) (neg2 b78) b80 b189 b25
  have b79 : ¬ v 79 := u4x2 (d19084 v h) (neg2 b78) b29 b25
  have b26 : v 26 := u7x0 (d21030 v h) b79 (neg2 b2) (neg2 b78) b80 b73 b77
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b67 : v 67 := u7x2 (d18985 v h) (neg2 b27) b189 (neg2 b26) (neg2 b2) b153 b25
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : v 20 := u5x0 h.g13.c1445 b77 (neg2 b74) b79 b80
  exact u7x7 (d21027 v h) (neg2 b20) b115 (neg2 b74) b153 (neg2 b2) b17 b189

theorem d21032 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 5 ∨ ¬ v 78 ∨ v 80 ∨ v 73 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : ¬ v 107 := u6x1 (d15295 v h) b80 b77 b27 (neg2 b5) (neg2 b6)
  exact u3x3 (d17353 v h) b73 b106 b107

theorem d21033 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b153 : v 153 := u6x0 (d21031 v h) (neg2 b2) (neg2 b78) b80 b189 b25
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b3 : v 3 := u4x0 (d21014 v h) b80 b189 b25
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b27 : v 27 := u6x0 (d21032 v h) (neg2 b5) (neg2 b78) b80 b73 b25
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b79 : v 79 := u7x1 (d21030 v h) b26 (neg2 b2) (neg2 b78) b80 b73 b77
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b152 : v 152 := u5x3 (d17164 v h) b25 (neg2 b78) (neg2 b153) b151
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  have b33 : v 33 := u6x3 (d17569 v h) (neg2 b74) b151 b115 (neg2 b153) b17
  have b235 : ¬ v 235 := u6x1 (d16975 v h) b19 b310 (neg2 b74) b311 b309
  have b248 : v 248 := u5x0 (d16971 v h) b310 (neg2 b74) b311 b309
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b75 : v 75 := u6x0 (d17867 v h) (neg2 b153) (neg2 b41) (neg2 b33) b76 b17
  have b12 : ¬ v 12 := u7x0 (d17868 v h) (neg2 b41) (neg2 b5) (neg2 b33) b189 (neg2 b6) (neg2 b3)
  have b49 : v 49 := u4x3 (d8008 v h) (neg2 b153) b17 b235
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b252 : v 252 := u5x0 (d17020 v h) b337 b338 b339 (neg2 b75)
  have b22 : v 22 := u6x1 (d17022 v h) (neg2 b248) b337 b338 b339 (neg2 b75)
  have b14 : ¬ v 14 := u7x2 (d16793 v h) (neg2 b41) (neg2 b49) (neg2 b6) b76 b73 (neg2 b3)
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b23 : v 23 := u6x1 (d16972 v h) (neg2 b252) b310 (neg2 b74) b311 b309
  exact u7x7 (d15994 v h) b230 b14 (neg2 b23) b194 b122 b12 (neg2 b22)

theorem d21034 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 26 ∨ ¬ v 244 ∨ v 359 ∨ v 303 ∨ ¬ v 199 ∨ v 314 ∨ v 270 ∨ v 302 ∨ v 358 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b76 : ¬ v 76 := u5x3 (d20573 v h) b17 (neg2 b78) b106 b25
  have b272 : v 272 := u4x2 (d17376 v h) b25 b271 b270
  have b29 : v 29 := u6x1 (d16983 v h) (neg2 b244) b315 (neg2 b78) b314 b313
  have b248 : v 248 := u5x0 (d16978 v h) b315 (neg2 b78) b314 b313
  have b75 : v 75 := u5x3 h.g14.c1689 b27 b73 (neg2 b78) b76
  have b30 : v 30 := u3x2 h.g46.c6525 (neg2 b272) (neg2 b248)
  have b68 : v 68 := u9x6 (d20746 v h) (neg2 b26) (neg2 b244) b302 (neg2 b75) b17 b303 (neg2 b29) (neg2 b2)
  have b11 : v 11 := u5x1 (d17060 v h) (neg2 b248) (neg2 b68) b359 b358
  exact u4x4 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26) (neg2 b30)

theorem d21035 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 244 ∨ v 5 ∨ ¬ v 199 ∨ v 338 ∨ v 366 ∨ v 310 ∨ v 314 ∨ v 270 ∨ v 302 ∨ v 330 ∨ v 358 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b303 : ¬ v 303 := u3x0 h.g48.c6780 (neg2 b199) b5
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b27 : v 27 := u14x0 (d21034 v h) (neg2 b26) (neg2 b244) b359 b303 (neg2 b199) b314 b270 b302 b358 (neg2 b2) (neg2 b78) b17 b25
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b21 : v 21 := u12x0 (d9773 v h) (neg2 b244) b311 b367 b339 b365 b309 b337 b310 b338 b366 b5
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b68 : ¬ v 68 := u5x2 (d17059 v h) (neg2 b244) b9 b359 b358
  have b67 : ¬ v 67 := u5x2 (d17010 v h) (neg2 b244) b9 b330 b331
  exact u5x5 h.g14.c1581 b25 b29 (neg2 b78) b67 b68

theorem d21036 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 78 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u4x0 (d21014 v h) b80 b189 b25
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b153 : v 153 := u6x0 (d21031 v h) (neg2 b2) (neg2 b78) b80 b189 b25
  have b358 : ¬ v 358 := u2x0 (d12940 v h) (neg2 b153)
  have b330 : ¬ v 330 := u2x0 (d12941 v h) (neg2 b153)
  have b302 : ¬ v 302 := u2x0 (d12942 v h) (neg2 b153)
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b270 : ¬ v 270 := u3x0 h.g45.c6505 (neg2 b153) b25
  have b314 : ¬ v 314 := u3x0 h.g49.c6869 (neg2 b153) b25
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7300 (neg2 b153) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b5 : ¬ v 5 := u6x0 (d21033 v h) (neg2 b2) (neg2 b78) b80 b189 b25
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b26 : ¬ v 26 := u16x0 (d21035 v h) (neg2 b244) b5 (neg2 b199) b338 b366 b310 b314 b270 b302 b330 b358 (neg2 b2) (neg2 b78) b17 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b79 : v 79 := u7x1 (d21030 v h) b26 (neg2 b2) (neg2 b78) b80 b73 b77
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b152 : v 152 := u5x3 (d17164 v h) b25 (neg2 b78) (neg2 b153) b151
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  have b33 : v 33 := u6x3 (d17569 v h) (neg2 b74) b151 b115 (neg2 b153) b17
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  exact u4x4 (d19534 v h) b5 b35 b43 b189

theorem d21037 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 78 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u5x0 (d21036 v h) (neg2 b78) b80 b189 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : v 3 := u4x0 (d21014 v h) b80 b189 b25
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : ¬ v 33 := u7x3 (d17672 v h) b153 b80 b77 (neg2 b6) b189 (neg2 b3)
  have b27 : ¬ v 27 := u6x2 (d20831 v h) (neg2 b26) b153 (neg2 b34) b189 b25
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : ¬ v 5 := u6x1 (d21032 v h) b27 (neg2 b78) b80 b73 b25
  have b76 : ¬ v 76 := u5x3 (d20573 v h) b17 (neg2 b78) b106 b25
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b75 : v 75 := u5x3 h.g14.c1689 b27 b73 (neg2 b78) b76
  have b68 : v 68 := u6x2 (d20422 v h) (neg2 b34) b67 b17 b33 b66
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  exact u4x4 (d17111 v h) b116 b115 b25 (neg2 b78)

theorem d21038 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 19 ∨ ¬ v 78 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b153 : v 153 := u5x0 (d21037 v h) (neg2 b78) b80 b189 b25
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b2 : ¬ v 2 := u5x0 (d21036 v h) (neg2 b78) b80 b189 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : v 3 := u4x0 (d21014 v h) b80 b189 b25
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b76 : ¬ v 76 := u5x3 (d20573 v h) b17 (neg2 b78) b106 b25
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b235 : ¬ v 235 := u6x1 (d17021 v h) b19 b337 b338 b339 (neg2 b75)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b152 : v 152 := u5x3 (d17164 v h) b25 (neg2 b78) (neg2 b153) b151
  have b49 : v 49 := u4x3 (d8008 v h) (neg2 b153) b17 b235
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  have b33 : v 33 := u3x2 h.g25.c3454 (neg2 b152) (neg2 b84)
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b16 : ¬ v 16 := u6x0 (d17899 v h) (neg2 b41) (neg2 b33) b189 (neg2 b6) (neg2 b3)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b14 : ¬ v 14 := u7x2 (d16793 v h) (neg2 b41) (neg2 b49) (neg2 b6) b76 b73 (neg2 b3)
  have b8 : v 8 := u5x0 h.g11.c1209 b77 (neg2 b70) b14 b16
  have b79 : ¬ v 79 := u4x2 (d19084 v h) (neg2 b78) b29 b25
  have b46 : ¬ v 46 := u8x2 (d17937 v h) (neg2 b49) (neg2 b8) b80 b77 (neg2 b41) b79 (neg2 b3)
  exact u7x7 (d17953 v h) b80 b46 b77 (neg2 b70) (neg2 b41) b79 (neg2 b3)

theorem d21039 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 74 ∨ ¬ v 27 ∨ ¬ v 5 ∨ ¬ v 267 ∨ v 310 ∨ ¬ v 26 ∨ ¬ v 34 ∨ v 309 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b172 : ¬ v 172 := u4x0 (d19541 v h) b37 b9 b189
  have b244 : ¬ v 244 := u6x0 (d16976 v h) b21 b310 (neg2 b74) b311 b309
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d21040 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 78 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b153 : v 153 := u5x0 (d21037 v h) (neg2 b78) b80 b189 b25
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b2 : ¬ v 2 := u5x0 (d21036 v h) (neg2 b78) b80 b189 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b3 : v 3 := u4x0 (d21014 v h) b80 b189 b25
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : v 27 := u6x0 (d21032 v h) (neg2 b5) (neg2 b78) b80 b73 b25
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b106 : v 106 := u6x0 (d21038 v h) b19 (neg2 b78) b80 b189 b25
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b235 : ¬ v 235 := u6x1 (d16975 v h) b19 b310 (neg2 b74) b311 b309
  have b49 : v 49 := u4x3 (d8008 v h) (neg2 b153) b17 b235
  have b29 : ¬ v 29 := u10x0 (d21039 v h) (neg2 b74) (neg2 b27) (neg2 b5) (neg2 b267) b310 (neg2 b26) (neg2 b34) b309 b189
  have b79 : ¬ v 79 := u4x2 (d19084 v h) (neg2 b78) b29 b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b59 : ¬ v 59 := u7x0 (d14861 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b57 : v 57 := u4x2 (d13273 v h) b59 (neg2 b153) (neg2 b199)
  have b54 : v 54 := u5x2 h.g20.c2673 b52 b77 b79 b80
  have b62 : ¬ v 62 := u4x3 h.g9.c761 (neg2 b49) (neg2 b54) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  exact u5x5 h.g21.c2998 b60 b77 b62 b79 b80

theorem d21041 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b2 : ¬ v 2 := u5x0 (d21036 v h) (neg2 b78) b80 b189 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b153 : v 153 := u5x0 (d21037 v h) (neg2 b78) b80 b189 b25
  have b270 : ¬ v 270 := u3x0 h.g45.c6505 (neg2 b153) b25
  have b314 : ¬ v 314 := u3x0 h.g49.c6869 (neg2 b153) b25
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7300 (neg2 b153) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b5 : ¬ v 5 := u5x0 (d21040 v h) (neg2 b78) b80 b189 b25
  have b19 : ¬ v 19 := u3x1 (d20431 v h) (neg2 b34) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b106 : v 106 := u6x0 (d21038 v h) b19 (neg2 b78) b80 b189 b25
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b21 : v 21 := u12x0 (d9773 v h) (neg2 b244) b311 b367 b339 b365 b309 b337 b310 b338 b366 b5
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b79 : ¬ v 79 := u4x2 (d19084 v h) (neg2 b78) b29 b25
  have b272 : ¬ v 272 := u3x0 h.g46.c6524 (neg2 b244) b29
  have b315 : v 315 := u6x2 (d16983 v h) (neg2 b244) b29 (neg2 b78) b314 b313
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  exact u3x3 h.g49.c6880 (neg2 b315) (neg2 b204) b28

theorem d21042 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 5 ∨ v 153 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d21041 v h) b80 b189 b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b3 : v 3 := u4x0 (d21014 v h) b80 b189 b25
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : ¬ v 20 := u7x0 (d21027 v h) b115 (neg2 b74) b153 (neg2 b2) b17 b189
  have b76 : ¬ v 76 := u4x0 (d16438 v h) b115 b17 (neg2 b74)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b41 : v 41 := u10x1 (d20788 v h) (neg2 b26) b80 b17 b153 b189 b78 (neg2 b2) b76 b25
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b14 : ¬ v 14 := u9x0 (d17666 v h) b77 b43 b35 (neg2 b5) b80 b78 b27 (neg2 b6)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  exact u5x5 h.g11.c1198 b8 b77 b78 b14 b80

theorem d21043 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 5 ∨ v 153 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d21041 v h) b80 b189 b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b2 : ¬ v 2 := u7x0 (d21042 v h) (neg2 b26) (neg2 b5) b153 b80 b189 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b27 : ¬ v 27 := u6x2 (d20831 v h) (neg2 b26) b153 (neg2 b34) b189 b25
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b43 : v 43 := u8x0 (d20878 v h) b35 (neg2 b5) b27 b78 (neg2 b70) b80 b25
  have b8 : ¬ v 8 := u7x0 (d18201 v h) (neg2 b43) b77 b80 (neg2 b5) b78 (neg2 b6)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  exact u5x5 h.g38.c4834 b27 b35 b168 b51 b59

theorem d21044 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 153 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d21041 v h) b80 b189 b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : ¬ v 20 := u7x0 (d21027 v h) b115 (neg2 b74) b153 (neg2 b2) b17 b189
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b43 : v 43 := u9x2 (d17666 v h) (neg2 b14) b77 b35 (neg2 b5) b80 b78 b27 (neg2 b6)
  have b47 : ¬ v 47 := u4x3 h.g3.c297 (neg2 b6) (neg2 b14) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  exact u5x5 h.g18.c2336 b44 b77 b78 b47 b80

theorem d21045 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 2 ∨ v 153 ∨ v 78 ∨ v 80 ∨ v 17 ∨ v 189 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b116 : v 116 := u6x1 (d20799 v h) (neg2 b107) b17 b153 b189 (neg2 b2)
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b21 : ¬ v 21 := u5x0 (d20685 v h) (neg2 b20) b153 b189 (neg2 b2)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b22 : v 22 := u5x2 h.g12.c1349 b17 b21 (neg2 b75) b68
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b38 : ¬ v 38 := u4x3 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b36)
  exact u4x4 (d19538 v h) b11 b38 b189 b153

theorem d21046 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 167 ∨ v 239 ∨ v 50 ∨ v 166 ∨ v 238 ∨ v 8 ∨ v 237 ∨ v 165 ∨ v 34 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inl z))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b240 : ¬ v 240 := u6x2 (d17286 v h) b8 (neg2 b69) b239 b238 b237
  have b168 : ¬ v 168 := u6x2 (d17181 v h) b8 (neg2 b69) b167 b165 b166
  exact u5x5 h.g36.c4588 b26 b34 b168 b50 b240

theorem d21047 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ v 153 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : ¬ v 26 := u6x0 (d21043 v h) (neg2 b5) b153 b80 b189 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d21041 v h) b80 b189 b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b34 : ¬ v 34 := u6x0 (d20929 v h) b153 b78 (neg2 b2) b80 b189
  have b27 : v 27 := u7x0 (d21044 v h) (neg2 b2) (neg2 b5) b153 b80 b189 b25
  have b107 : ¬ v 107 := u8x0 (d21045 v h) (neg2 b2) b153 b78 b80 b17 b189 b77
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : ¬ v 20 := u7x0 (d21027 v h) b115 (neg2 b74) b153 (neg2 b2) b17 b189
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b76 : ¬ v 76 := u4x0 (d16438 v h) b115 b17 (neg2 b74)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b165 : ¬ v 165 := u3x0 h.g26.c3535 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b54 : v 54 := u5x2 h.g19.c2592 b51 b73 b75 b76
  have b55 : ¬ v 55 := u4x3 h.g8.c670 (neg2 b38) (neg2 b39) (neg2 b54)
  have b52 : v 52 := u5x0 h.g20.c2661 b77 b78 b55 b80
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b36 : ¬ v 36 := u4x0 h.g7.c664 (neg2 b38) (neg2 b52) (neg2 b54)
  have b239 : ¬ v 239 := u3x0 h.g32.c4017 (neg2 b84) b36
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b69 : ¬ v 69 := u11x0 (d21046 v h) b167 b239 b50 b166 b238 b8 b237 b165 b34 b26
  have b70 : v 70 := u5x2 h.g15.c1844 b34 b69 b71 (neg2 b84)
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b63 : ¬ v 63 := u4x3 h.g8.c698 (neg2 b38) (neg2 b39) (neg2 b62)
  have b60 : ¬ v 60 := u4x2 h.g9.c776 (neg2 b52) (neg2 b54) (neg2 b62)
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d21048 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 261 ∨ ¬ v 70 ∨ ¬ v 5 ∨ v 78 ∨ v 80 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b43 : v 43 := u8x0 (d20878 v h) b35 (neg2 b5) b27 b78 (neg2 b70) b80 b25
  have b8 : ¬ v 8 := u7x0 (d18201 v h) (neg2 b43) b77 b80 (neg2 b5) b78 (neg2 b6)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  exact u5x5 h.g38.c4834 b27 b35 b168 b51 b59

theorem d21049 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ ¬ v 5 ∨ v 153 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u6x0 (d21047 v h) (neg2 b5) b153 b80 b189 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u4x0 (d21041 v h) b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b26 : ¬ v 26 := u6x0 (d21043 v h) (neg2 b5) b153 b80 b189 b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b7 : v 7 := u4x0 (d19599 v h) b36 b189 b153
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b157 : v 157 := u9x1 (d18074 v h) b2 b153 (neg2 b70) (neg2 b39) (neg2 b14) b156 b154 b189
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  exact u6x6 (d20591 v h) b153 b189 b37 b36 (neg2 b21) (neg2 b20)

theorem d21050 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 153 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b3 : v 3 := u4x0 (d21014 v h) b80 b189 b25
  have b33 : ¬ v 33 := u7x3 (d17672 v h) b153 b80 b77 (neg2 b6) b189 (neg2 b3)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u4x0 (d21041 v h) b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b2 : ¬ v 2 := u6x0 (d21047 v h) (neg2 b5) b153 b80 b189 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b27 : v 27 := u7x0 (d21048 v h) b261 (neg2 b70) (neg2 b5) b78 b80 b25
  have b106 : v 106 := u6x0 (d21049 v h) (neg2 b5) b153 b80 b189 b25
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b29 : v 29 := u6x1 (d7588 v h) b25 b80 b68 b78 b66
  have b67 : v 67 := u6x1 (d20422 v h) (neg2 b34) b68 b17 b33 b66
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b21 : ¬ v 21 := u3x1 (d20423 v h) (neg2 b34) (neg2 b37)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b23 : v 23 := u5x1 (d20796 v h) (neg2 b74) b21 b115 b17
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  exact u4x4 (d19536 v h) b13 b39 b189 b153

theorem d21051 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 153 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u5x0 (d21050 v h) b153 b80 b189 b25
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u4x0 (d21041 v h) b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b3 : v 3 := u4x0 (d21014 v h) b80 b189 b25
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b34 : ¬ v 34 := u6x0 (d20929 v h) b153 b78 (neg2 b2) b80 b189
  have b107 : ¬ v 107 := u8x0 (d21045 v h) (neg2 b2) b153 b78 b80 b17 b189 b77
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : ¬ v 20 := u7x0 (d21027 v h) b115 (neg2 b74) b153 (neg2 b2) b17 b189
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b76 : ¬ v 76 := u4x0 (d16438 v h) b115 b17 (neg2 b74)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b29 : v 29 := u8x0 (d17607 v h) (neg2 b35) b80 b68 b25 (neg2 b6) (neg2 b106) (neg2 b79)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b26 : ¬ v 26 := u8x1 (d21001 v h) (neg2 b29) (neg2 b2) b76 (neg2 b79) b153 b73 b189
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b19 : ¬ v 19 := u4x0 h.g4.c409 (neg2 b23) (neg2 b35) (neg2 b39)
  have b8 : v 8 := u5x0 h.g11.c1198 b77 b78 b14 b80
  have b43 : ¬ v 43 := u8x0 (d12472 v h) (neg2 b8) (neg2 b39) (neg2 b35) (neg2 b6) b78 b80 b77
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b44 : ¬ v 44 := u4x2 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b46)
  have b87 : ¬ v 87 := u5x3 h.g18.c2333 b44 b77 b78 b80
  have b41 : v 41 := u4x0 (d11926 v h) b87 b86 (neg2 b116)
  have b57 : ¬ v 57 := u7x4 (d16686 v h) (neg2 b41) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b49 : ¬ v 49 := u7x0 (d18166 v h) (neg2 b41) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b240 : v 240 := u5x4 h.g36.c4600 b26 b34 b42 b204
  exact u6x6 (d16974 v h) (neg2 b240) b20 b310 (neg2 b74) b311 b309

theorem d21052 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 153 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u5x0 (d21051 v h) b153 b80 b189 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b5 : ¬ v 5 := u5x0 (d21050 v h) b153 b80 b189 b25
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b19 : ¬ v 19 := u3x1 (d20431 v h) (neg2 b34) b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u4x0 (d21014 v h) b80 b189 b25
  have b33 : ¬ v 33 := u7x3 (d17672 v h) b153 b80 b77 (neg2 b6) b189 (neg2 b3)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u4x0 (d21041 v h) b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b68 : ¬ v 68 := u5x0 (d18124 v h) b5 (neg2 b79) b27 b19
  have b76 : ¬ v 76 := u5x3 (d17743 v h) b19 b5 b27 (neg2 b79)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b29 : v 29 := u8x0 (d17607 v h) (neg2 b35) b80 b68 b25 (neg2 b6) (neg2 b106) (neg2 b79)
  have b67 : v 67 := u6x1 (d20422 v h) (neg2 b34) b68 b17 b33 b66
  have b74 : v 74 := u5x2 h.g14.c1683 b27 b73 (neg2 b79) b76
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b9 : ¬ v 9 := u4x0 h.g0.c79 (neg2 b11) (neg2 b29) (neg2 b30)
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b21 : ¬ v 21 := u3x1 (d20423 v h) (neg2 b34) (neg2 b37)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b75 : ¬ v 75 := u4x1 (d16373 v h) b21 b17 (neg2 b74)
  have b23 : v 23 := u5x1 (d20796 v h) (neg2 b74) b21 b115 b17
  have b57 : ¬ v 57 := u7x4 (d16686 v h) (neg2 b41) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b49 : ¬ v 49 := u7x0 (d18166 v h) (neg2 b41) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  have b8 : v 8 := u3x1 (d12732 v h) b261 (neg2 b168)
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d21053 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u4x0 (d21041 v h) b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b3 : v 3 := u4x0 (d21014 v h) b80 b189 b25
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b33 : ¬ v 33 := u7x3 (d17672 v h) b153 b80 b77 (neg2 b6) b189 (neg2 b3)
  have b5 : ¬ v 5 := u5x0 (d21050 v h) b153 b80 b189 b25
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b2 : ¬ v 2 := u5x0 (d21051 v h) b153 b80 b189 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b27 : v 27 := u5x0 (d21052 v h) b153 b80 b189 b25
  have b26 : ¬ v 26 := u6x0 (d20831 v h) b153 (neg2 b27) (neg2 b34) b189 b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b29 : v 29 := u6x1 (d7588 v h) b25 b80 b68 b78 b66
  have b67 : v 67 := u6x1 (d20422 v h) (neg2 b34) b68 b17 b33 b66
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b20 : v 20 := u5x0 h.g13.c1442 b77 b78 b23 b80
  have b21 : v 21 := u5x2 (d20796 v h) (neg2 b74) b23 b115 b17
  have b8 : v 8 := u5x0 h.g11.c1198 b77 b78 b14 b80
  exact u8x8 (d17893 v h) (neg2 b8) (neg2 b29) (neg2 b6) (neg2 b27) (neg2 b20) b153 (neg2 b21) b189

theorem d21054 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 311 ∨ ¬ v 199 ∨ v 310 ∨ v 342 ∨ v 270 ∨ ¬ v 79 ∨ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b272 : v 272 := u4x2 (d17376 v h) b25 b271 b270
  have b252 : v 252 := u5x0 (d17027 v h) (neg2 b79) b341 b342 b343
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b23 : v 23 := u6x1 (d16972 v h) (neg2 b252) b310 (neg2 b74) b311 b309
  have b31 : v 31 := u3x2 h.g46.c6526 (neg2 b272) (neg2 b252)
  have b28 : v 28 := u6x1 (d17029 v h) (neg2 b240) (neg2 b79) b341 b342 b343
  have b20 : v 20 := u6x1 (d16974 v h) (neg2 b240) b310 (neg2 b74) b311 b309
  exact u4x4 h.g4.c385 (neg2 b20) (neg2 b23) (neg2 b28) (neg2 b31)

theorem d21055 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ ¬ v 5 ∨ ¬ v 2 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u4x0 (d21041 v h) b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b153 : v 153 := u4x0 (d21053 v h) b80 b189 b25
  have b270 : ¬ v 270 := u3x0 h.g45.c6505 (neg2 b153) b25
  have b342 : ¬ v 342 := u3x0 h.g52.c7101 (neg2 b153) b25
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b27 : v 27 := u9x0 (d21054 v h) b311 (neg2 b199) b310 b342 b270 (neg2 b79) b17 b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b3 : v 3 := u4x0 (d21014 v h) b80 b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b101 : ¬ v 101 := u3x1 (d12735 v h) b106 (neg2 b111)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b34 : ¬ v 34 := u6x0 (d20804 v h) (neg2 b20) b80 b78 (neg2 b2) b77
  have b57 : v 57 := u4x2 (d13273 v h) b59 (neg2 b153) (neg2 b199)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b41 : ¬ v 41 := u6x0 (d17648 v h) (neg2 b57) (neg2 b3) b80 b77 b78
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  exact u12x12 (d20803 v h) (neg2 b116) b4 (neg2 b27) b101 b41 (neg2 b158) b80 (neg2 b153) b189 b78 (neg2 b2) b25

theorem d21056 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 2 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b153 : v 153 := u4x0 (d21053 v h) b80 b189 b25
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u4x0 (d21041 v h) b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b3 : v 3 := u4x0 (d21014 v h) b80 b189 b25
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b106 : v 106 := u6x0 (d21055 v h) (neg2 b5) (neg2 b2) b80 b189 b25
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b76 : ¬ v 76 := u4x0 (d16438 v h) b115 b17 (neg2 b74)
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b235 : ¬ v 235 := u6x1 (d16975 v h) b19 b310 (neg2 b74) b311 b309
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  have b49 : v 49 := u4x3 (d8008 v h) (neg2 b153) b17 b235
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b14 : ¬ v 14 := u7x2 (d16793 v h) (neg2 b41) (neg2 b49) (neg2 b6) b76 b73 (neg2 b3)
  have b57 : ¬ v 57 := u6x1 (d17648 v h) (neg2 b41) (neg2 b3) b80 b77 b78
  have b8 : v 8 := u5x0 h.g11.c1198 b77 b78 b14 b80
  have b59 : v 59 := u4x0 (d13273 v h) (neg2 b153) b57 (neg2 b199)
  exact u7x7 (d17467 v h) (neg2 b8) b80 (neg2 b5) (neg2 b59) b78 b77 (neg2 b6)

theorem d21057 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 275 ∨ ¬ v 2 ∨ ¬ v 267 ∨ v 338 ∨ v 342 ∨ v 274 ∨ v 78 ∨ v 80 ∨ v 337 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b343 : ¬ v 343 := u2x0 h.g52.c7108 b216
  have b21 : v 21 := u6x1 (d17025 v h) (neg2 b244) b337 b338 b339 (neg2 b75)
  have b29 : v 29 := u6x1 (d17031 v h) (neg2 b244) (neg2 b79) b341 b342 b343
  have b26 : ¬ v 26 := u3x0 (d20403 v h) (neg2 b29) (neg2 b21)
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b52 : ¬ v 52 := u3x2 (d20411 v h) (neg2 b50) (neg2 b20)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

theorem d21058 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b153 : v 153 := u4x0 (d21053 v h) b80 b189 b25
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b342 : ¬ v 342 := u3x0 h.g52.c7101 (neg2 b153) b25
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u4x0 (d21041 v h) b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b3 : v 3 := u4x0 (d21014 v h) b80 b189 b25
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b5 : ¬ v 5 := u5x0 (d21056 v h) (neg2 b2) b80 b189 b25
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b49 : v 49 := u4x3 (d8008 v h) (neg2 b153) b17 b235
  have b75 : ¬ v 75 := u11x0 (d21057 v h) b275 (neg2 b2) (neg2 b267) b338 b342 b274 b78 b80 b337 b25
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b76 : ¬ v 76 := u4x0 (d16438 v h) b115 b17 (neg2 b74)
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b41 : ¬ v 41 := u7x1 (d18166 v h) (neg2 b49) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  exact u3x3 h.g23.c3222 (neg2 b116) (neg2 b88) b41

theorem d21059 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 74 ∨ v 23 ∨ ¬ v 75 ∨ ¬ v 57 ∨ ¬ v 70 ∨ ¬ v 153 ∨ ¬ v 79 ∨ ¬ v 3 ∨ v 80 ∨ v 17 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b252 : v 252 := u5x0 (d17020 v h) b337 b338 b339 (neg2 b75)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b366 : ¬ v 366 := u3x0 h.g54.c7300 (neg2 b153) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b235 : ¬ v 235 := u6x1 (d17021 v h) b19 b337 b338 b339 (neg2 b75)
  have b76 : ¬ v 76 := u6x4 (d17070 v h) (neg2 b252) b23 b367 b365 b366
  have b49 : v 49 := u4x3 (d8008 v h) (neg2 b153) b17 b235
  have b33 : ¬ v 33 := u6x5 (d14817 v h) b76 (neg2 b57) b73 (neg2 b3) b74
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  exact u11x11 (d17572 v h) b76 b51 b74 b80 b33 (neg2 b6) (neg2 b153) (neg2 b70) (neg2 b79) b17 (neg2 b3)

theorem d21060 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 5 ∨ v 78 ∨ v 80 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d21061 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 5 ∨ ¬ v 70 ∨ ¬ v 34 ∨ ¬ v 153 ∨ v 78 ∨ ¬ v 3 ∨ v 80 ∨ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b57 : v 57 := u4x2 (d13273 v h) b59 (neg2 b153) (neg2 b199)
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b252 : v 252 := u5x0 (d17020 v h) b337 b338 b339 (neg2 b75)
  have b19 : ¬ v 19 := u6x0 (d21060 v h) (neg2 b20) (neg2 b5) b78 b80 b25
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b74 : v 74 := u12x1 (d21059 v h) b19 b23 (neg2 b75) (neg2 b57) (neg2 b70) (neg2 b153) (neg2 b79) (neg2 b3) b80 b17 (neg2 b6)
  exact u6x6 (d16972 v h) (neg2 b252) b23 b310 (neg2 b74) b311 b309

theorem d21062 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 70 ∨ ¬ v 34 ∨ ¬ v 153 ∨ v 78 ∨ ¬ v 3 ∨ v 80 ∨ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b57 : v 57 := u4x2 (d13273 v h) b59 (neg2 b153) (neg2 b199)
  have b75 : ¬ v 75 := u10x0 (d21061 v h) (neg2 b5) (neg2 b70) (neg2 b34) (neg2 b153) b78 (neg2 b3) b80 b17 b25
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b76 : ¬ v 76 := u4x0 (d16438 v h) b115 b17 (neg2 b74)
  have b33 : v 33 := u6x3 (d17569 v h) (neg2 b74) b151 b115 (neg2 b153) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u8x8 (d17398 v h) b75 (neg2 b84) b59 (neg2 b57) b35 (neg2 b33) b76 b73

theorem d21063 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 70 ∨ ¬ v 34 ∨ ¬ v 153 ∨ v 78 ∨ ¬ v 3 ∨ v 80 ∨ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b5 : ¬ v 5 := u9x0 (d21062 v h) (neg2 b70) (neg2 b34) (neg2 b153) b78 (neg2 b3) b80 b17 b25
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b49 : v 49 := u4x3 (d8008 v h) (neg2 b153) b17 b235
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b19 : ¬ v 19 := u3x1 (d20431 v h) (neg2 b34) b5
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7300 (neg2 b153) b17
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b252 : v 252 := u5x0 (d17020 v h) b337 b338 b339 (neg2 b75)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b74 : ¬ v 74 := u6x3 (d16972 v h) (neg2 b252) b23 b310 b311 b309
  have b76 : ¬ v 76 := u6x4 (d17070 v h) (neg2 b252) b23 b367 b365 b366
  have b33 : v 33 := u11x4 (d17572 v h) b76 b51 b74 b80 (neg2 b6) (neg2 b153) (neg2 b70) (neg2 b79) b17 (neg2 b3)
  have b55 : v 55 := u5x3 h.g19.c2580 b51 b73 b74 b76
  exact u4x4 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b49) (neg2 b55)

theorem d21064 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr z))
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b3 : v 3 := u4x0 (d21014 v h) b80 b189 b25
  have b78 : ¬ v 78 := u4x0 (d21041 v h) b80 b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : v 153 := u4x0 (d21053 v h) b80 b189 b25
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b2 : ¬ v 2 := u4x0 (d21058 v h) b80 b189 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : ¬ v 5 := u9x0 (d21062 v h) (neg2 b70) (neg2 b34) (neg2 b153) b78 (neg2 b3) b80 b17 b25
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b49 : v 49 := u4x3 (d8008 v h) (neg2 b153) b17 b235
  have b75 : ¬ v 75 := u9x0 (d21063 v h) (neg2 b70) (neg2 b34) (neg2 b153) b78 (neg2 b3) b80 b17 b25
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b76 : ¬ v 76 := u4x0 (d16438 v h) b115 b17 (neg2 b74)
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b41 : ¬ v 41 := u7x1 (d18166 v h) (neg2 b49) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  exact u3x3 h.g23.c3222 (neg2 b116) (neg2 b88) b41

theorem d21065 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 153 ∨ ¬ v 74 ∨ ¬ v 110 ∨ v 67 ∨ v 17 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b66 : ¬ v 66 := u4x1 (d21025 v h) (neg2 b110) (neg2 b74) (neg2 b2)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b21 : ¬ v 21 := u5x0 (d20685 v h) (neg2 b20) b153 b189 (neg2 b2)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b24 : v 24 := u5x4 h.g12.c1330 b17 b21 b66 b67
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g5.c414 (neg2 b20) (neg2 b24) (neg2 b36)
  exact u4x4 (d19517 v h) b15 b40 b189 b153

theorem d21066 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 74 ∨ ¬ v 110 ∨ ¬ v 27 ∨ v 67 ∨ ¬ v 29 ∨ ¬ v 78 ∨ v 17 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u7x0 (d21065 v h) b153 (neg2 b74) (neg2 b110) b67 b17 b189
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  exact u6x6 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)

theorem d21067 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr z))
  have b80 : v 80 := u3x0 (d21064 v h) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b27 : v 27 := u5x0 h.g14.c1690 b73 (neg2 b78) b75 (neg2 b80)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b153 : v 153 := u9x0 (d21066 v h) (neg2 b74) (neg2 b110) (neg2 b27) b67 (neg2 b29) (neg2 b78) b17 b189
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b151 : v 151 := u5x4 (d17164 v h) b25 (neg2 b78) (neg2 b153) b152
  have b87 : v 87 := u2x1 h.g25.c3441 (neg2 b151)
  have b33 : v 33 := u3x2 h.g25.c3446 (neg2 b151) (neg2 b83)
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b76 : v 76 := u6x4 (d17867 v h) b75 (neg2 b153) (neg2 b41) (neg2 b33) b17
  have b69 : ¬ v 69 := u7x2 (d17900 v h) (neg2 b41) (neg2 b33) b189 (neg2 b6) b79 (neg2 b3)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u3x0 (d20403 v h) (neg2 b29) (neg2 b21)
  exact u3x3 (d12742 v h) b26 b101 (neg2 b78)

theorem d21068 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr z))
  have b78 : ¬ v 78 := u3x0 (d21067 v h) b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u3x0 (d21064 v h) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : v 115 := u4x1 (d17107 v h) b116 (neg2 b74) b17
  exact u3x3 h.g23.c3213 (neg2 b115) (neg2 b79) b25

theorem d21069 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 112 ∨ ¬ v 34 ∨ v 66 ∨ v 153 ∨ ¬ v 75 ∨ v 17 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b112 : v 112 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : v 20 := u3x2 h.g22.c3187 (neg2 b112) (neg2 b76)
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  exact u6x6 (d20591 v h) b153 b189 b37 b36 (neg2 b21) (neg2 b20)

theorem d21070 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 41 ∨ ¬ v 39 ∨ v 14 ∨ v 153 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b80 : v 80 := u3x0 (d21064 v h) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b107 : v 107 := u3x0 (d21068 v h) b189 b25
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b3 : v 3 := u3x0 (d17105 v h) b116 b115
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : ¬ v 33 := u6x1 (d17513 v h) (neg2 b6) b153 b189 (neg2 b70) (neg2 b3)
  have b2 : ¬ v 2 := u6x5 (d20799 v h) (neg2 b107) b116 b17 b153 b189
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b26 : ¬ v 26 := u4x0 h.g6.c516 (neg2 b31) (neg2 b34) (neg2 b39)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b67 : ¬ v 67 := u5x0 (d19061 v h) b116 b2 b41 b157
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b68 : v 68 := u6x2 (d20422 v h) (neg2 b34) b67 b17 b33 b66
  have b37 : ¬ v 37 := u4x2 h.g6.c528 (neg2 b29) (neg2 b31) (neg2 b39)
  have b13 : v 13 := u4x2 (d13914 v h) b14 (neg2 b68) b2
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  exact u4x4 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29) (neg2 b31)

theorem d21071 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 5 ∨ v 153 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b80 : v 80 := u3x0 (d21064 v h) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b107 : v 107 := u3x0 (d21068 v h) b189 b25
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b3 : v 3 := u3x0 (d17105 v h) b116 b115
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : ¬ v 33 := u6x1 (d17513 v h) (neg2 b6) b153 b189 (neg2 b70) (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b2 : ¬ v 2 := u6x5 (d20799 v h) (neg2 b107) b116 b17 b153 b189
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b74 : ¬ v 74 := u4x2 (d17107 v h) b116 b115 b17
  have b78 : ¬ v 78 := u3x0 (d21067 v h) b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b35 : ¬ v 35 := u7x0 (d12455 v h) b79 b77 (neg2 b6) (neg2 b70) (neg2 b5) b78
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b76 : ¬ v 76 := u8x0 (d21069 v h) (neg2 b112) (neg2 b34) b66 b153 (neg2 b75) b17 b189
  have b14 : ¬ v 14 := u6x0 (d17842 v h) b74 (neg2 b6) b76 b17 (neg2 b3)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b41 : ¬ v 41 := u13x0 (d17852 v h) (neg2 b39) (neg2 b5) b25 b115 (neg2 b70) b74 (neg2 b6) b76 b189 b79 b73 (neg2 b3)
  have b31 : ¬ v 31 := u7x0 (d21070 v h) b41 (neg2 b39) b14 b153 b189 b25
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b29 : v 29 := u5x1 h.g13.c1579 b25 b66 b31 (neg2 b80)
  have b27 : v 27 := u5x0 h.g14.c1687 b73 b74 b31 (neg2 b80)
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b69 : v 69 := u5x1 h.g14.c1624 b26 b30 b31 (neg2 b80)
  have b216 : ¬ v 216 := u5x2 (d17260 v h) (neg2 b69) b14 b214 b215
  have b252 : ¬ v 252 := u5x2 (d17307 v h) (neg2 b69) b14 b251 b250
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d21072 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 153 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b80 : v 80 := u3x0 (d21064 v h) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b107 : v 107 := u3x0 (d21068 v h) b189 b25
  have b2 : ¬ v 2 := u6x5 (d20799 v h) (neg2 b107) b116 b17 b153 b189
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b74 : ¬ v 74 := u4x2 (d17107 v h) b116 b115 b17
  have b3 : v 3 := u3x0 (d17105 v h) b116 b115
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : v 27 := u5x0 h.g14.c1684 b73 b74 (neg2 b79) (neg2 b80)
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b41 : ¬ v 41 := u6x4 (d18009 v h) b2 b156 b101 b157 (neg2 b3)
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  exact u4x4 (d17108 v h) b116 b115 b41 (neg2 b86)

theorem d21073 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr z))
  have b80 : v 80 := u3x0 (d21064 v h) b189 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b107 : v 107 := u3x0 (d21068 v h) b189 b25
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b74 : ¬ v 74 := u4x2 (d17107 v h) b116 b115 b17
  have b3 : v 3 := u3x0 (d17105 v h) b116 b115
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b78 : ¬ v 78 := u3x0 (d21067 v h) b189 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b2 : ¬ v 2 := u6x5 (d20799 v h) (neg2 b107) b116 b17 b153 b189
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u6x1 (d17513 v h) (neg2 b6) b153 b189 (neg2 b70) (neg2 b3)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b79 : ¬ v 79 := u4x0 (d21072 v h) b153 b189 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b5 : ¬ v 5 := u5x1 (d21071 v h) b79 b153 b189 b25
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b19 : ¬ v 19 := u3x1 (d20431 v h) (neg2 b34) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b76 : ¬ v 76 := u8x0 (d21069 v h) (neg2 b112) (neg2 b34) b66 b153 (neg2 b75) b17 b189
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b68 : v 68 := u6x2 (d20422 v h) (neg2 b34) b67 b17 b33 b66
  have b14 : ¬ v 14 := u6x0 (d17842 v h) b74 (neg2 b6) b76 b17 (neg2 b3)
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b27 : ¬ v 27 := u17x5 (d17846 v h) (neg2 b35) b41 b67 (neg2 b13) b25 b14 b115 b151 b101 b74 (neg2 b6) b76 b33 b189 b79 b73
  have b199 : v 199 := u4x2 (d8011 v h) b17 b235 b41
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b9 : ¬ v 9 := u4x0 h.g0.c80 (neg2 b13) (neg2 b29) (neg2 b31)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  exact u5x5 (d17059 v h) (neg2 b244) b9 (neg2 b68) b359 b358

theorem d21074 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr z)
  have b17 : ¬ v 17 := u3x0 (d20997 v h) b189 b25
  have b80 : v 80 := u3x0 (d21064 v h) b189 b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b78 : ¬ v 78 := u3x0 (d21067 v h) b189 b25
  have b107 : v 107 := u3x0 (d21068 v h) b189 b25
  have b153 : v 153 := u3x0 (d21073 v h) b189 b25
  have b41 : ¬ v 41 := u6x2 (d20814 v h) (neg2 b107) b17 (neg2 b80) (neg2 b153) b25
  exact u6x6 (d20811 v h) b41 b116 b152 (neg2 b153) b78 b25

theorem d21075 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 80 ∨ ¬ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b41 : ¬ v 41 := u7x3 (d20726 v h) b80 (neg2 b189) b79 (neg2 b78) (neg2 b2) b25
  have b3 : ¬ v 3 := u7x1 (d20883 v h) b79 (neg2 b2) b41 b80 (neg2 b17) b25
  exact u4x4 (d11056 v h) (neg2 b189) b4 b41 b3

theorem d21076 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 80 ∨ ¬ v 17 ∨ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : v 79 := u7x0 (d21075 v h) b4 (neg2 b2) (neg2 b78) b80 (neg2 b17) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b41 : ¬ v 41 := u8x5 (d20745 v h) (neg2 b17) b153 (neg2 b49) (neg2 b33) b80 (neg2 b2) b77
  have b26 : ¬ v 26 := u11x0 (d20698 v h) b153 (neg2 b49) (neg2 b33) b80 (neg2 b29) (neg2 b79) (neg2 b189) b41 (neg2 b2) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b3 : v 3 := u4x3 (d11056 v h) (neg2 b189) b4 b41
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b21 : v 21 := u8x1 (d20697 v h) (neg2 b17) b153 (neg2 b49) (neg2 b33) b80 (neg2 b57) (neg2 b2)
  have b61 : ¬ v 61 := u4x3 h.g5.c480 (neg2 b17) (neg2 b21) (neg2 b57)
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b53 : ¬ v 53 := u4x3 h.g5.c452 (neg2 b17) (neg2 b21) (neg2 b49)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  exact u5x5 h.g40.c5241 b10 b37 b158 b53 b61

theorem d21077 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 78 ∨ v 80 ∨ ¬ v 17 ∨ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b4 : v 4 := u7x0 (d21076 v h) (neg2 b2) (neg2 b78) b80 (neg2 b17) b153 b25
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b3 : ¬ v 3 := u3x1 (d20386 v h) (neg2 b17) (neg2 b4)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b26)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b41 : ¬ v 41 := u7x3 (d20726 v h) b80 (neg2 b189) b79 (neg2 b78) (neg2 b2) b25
  exact u7x7 (d20687 v h) b80 b101 (neg2 b17) b79 (neg2 b189) b41 b25

theorem d21078 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 5 ∨ ¬ v 244 ∨ v 261 ∨ ¬ v 26 ∨ ¬ v 70 ∨ ¬ v 78 ∨ v 80 ∨ ¬ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b27 : v 27 := u7x4 (d18720 v h) b79 b80 (neg2 b5) (neg2 b6) b77 (neg2 b70)
  have b3 : ¬ v 3 := u6x4 (d20574 v h) b80 b79 (neg2 b17) (neg2 b70) b25
  have b29 : v 29 := u8x0 (d18777 v h) (neg2 b244) (neg2 b78) (neg2 b8) b315 b271 b261 b25
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  exact u8x8 (d18778 v h) (neg2 b27) (neg2 b29) (neg2 b6) (neg2 b244) (neg2 b26) b307 b3 (neg2 b70)

theorem d21079 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 2 ∨ ¬ v 78 ∨ ¬ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  exact u4x4 (d19498 v h) b34 b50 (neg2 b158) b2

theorem d21080 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 67 ∨ ¬ v 29 ∨ v 33 ∨ v 3 ∨ ¬ v 26 ∨ v 2 ∨ ¬ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b34 : ¬ v 34 := u7x1 (d18960 v h) b67 b33 (neg2 b26) b68 b66 b25
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b49 : ¬ v 49 := u3x0 (d20383 v h) (neg2 b17) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b50)
  exact u5x5 h.g19.c2469 b49 b53 b66 (neg2 b91) b68

theorem d21081 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 80 ∨ ¬ v 17 ∨ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b2 : ¬ v 2 := u6x0 (d21077 v h) (neg2 b78) b80 (neg2 b17) b153 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b79 : ¬ v 79 := u5x0 (d21079 v h) b2 (neg2 b78) (neg2 b17) b25
  have b41 : v 41 := u7x5 (d20687 v h) b80 b101 (neg2 b17) b79 (neg2 b189) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b3 : ¬ v 3 := u6x4 (d20574 v h) b80 b79 (neg2 b17) (neg2 b70) b25
  have b5 : ¬ v 5 := u10x1 (d21078 v h) b79 (neg2 b244) b261 (neg2 b26) (neg2 b70) (neg2 b78) b80 (neg2 b17) b25
  have b33 : ¬ v 33 := u6x3 (d15645 v h) (neg2 b41) b80 (neg2 b17) b79 b77
  have b29 : v 29 := u8x0 (d18777 v h) (neg2 b244) (neg2 b78) (neg2 b8) b315 b271 b261 b25
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b27 : ¬ v 27 := u8x0 (d18778 v h) (neg2 b29) (neg2 b6) (neg2 b244) (neg2 b26) b307 b3 (neg2 b70)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b116 : ¬ v 116 := u9x0 (d21080 v h) b67 (neg2 b29) b33 b3 (neg2 b26) b2 (neg2 b17) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  exact u2x2 (d16352 v h) (neg2 b68) (neg2 b188)

theorem d21083 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 78 ∨ v 80 ∨ ¬ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b41 : v 41 := u6x2 (d20886 v h) b78 (neg2 b3) b80 (neg2 b17) b25
  exact u6x6 (d20924 v h) (neg2 b3) b78 (neg2 b41) b77 b80 (neg2 b17)

theorem d21084 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 80 ∨ ¬ v 17 ∨ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u5x0 (d21081 v h) b80 (neg2 b17) b153 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b3 : ¬ v 3 := u5x0 (d21083 v h) b78 b80 (neg2 b17) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b33 : v 33 := u5x2 (d18765 v h) (neg2 b79) (neg2 b189) b3 b25
  have b41 : ¬ v 41 := u8x5 (d20745 v h) (neg2 b17) b153 (neg2 b49) (neg2 b33) b80 (neg2 b2) b77
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b4 : v 4 := u4x1 (d11056 v h) (neg2 b189) b41 b3
  have b67 : ¬ v 67 := u8x1 (d19012 v h) b41 (neg2 b189) b112 (neg2 b2) b3 b25 b101
  have b21 : v 21 := u8x1 (d20697 v h) (neg2 b17) b153 (neg2 b49) (neg2 b33) b80 (neg2 b57) (neg2 b2)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  exact u3x3 (d20425 v h) (neg2 b10) (neg2 b21) (neg2 b4)

theorem d21085 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 17 ∨ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u5x0 (d21081 v h) b80 (neg2 b17) b153 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b3 : ¬ v 3 := u5x0 (d21083 v h) b78 b80 (neg2 b17) b25
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b33 : v 33 := u5x2 (d18765 v h) (neg2 b79) (neg2 b189) b3 b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b2 : ¬ v 2 := u5x0 (d21084 v h) b80 (neg2 b17) b153 b25
  exact u4x4 (d19498 v h) b34 b50 (neg2 b158) b2

theorem d21086 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 2 ∨ ¬ v 17 ∨ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b80 : v 80 := u4x0 (d21085 v h) (neg2 b17) b153 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b79 : ¬ v 79 := u3x1 h.g28.c3677 (neg2 b187) b25
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b41 : ¬ v 41 := u8x5 (d20731 v h) (neg2 b17) b153 (neg2 b33) (neg2 b49) b79 (neg2 b2) b77
  have b20 : v 20 := u8x1 (d20729 v h) b153 (neg2 b17) (neg2 b33) (neg2 b49) b79 (neg2 b2) b77
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  exact u5x5 h.g38.c4915 b7 b36 b153 b52 (neg2 b240)

theorem d21087 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 2 ∨ ¬ v 17 ∨ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u5x0 (d21086 v h) (neg2 b2) (neg2 b17) b153 b25
  have b80 : v 80 := u4x0 (d21085 v h) (neg2 b17) b153 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b41 : v 41 := u9x2 (d20821 v h) b79 (neg2 b17) (neg2 b80) b153 (neg2 b189) b78 (neg2 b2) b25
  have b3 : ¬ v 3 := u6x3 (d20812 v h) b79 (neg2 b17) (neg2 b41) b78 b77
  have b33 : v 33 := u5x2 (d18764 v h) (neg2 b80) (neg2 b189) b3 b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b49 : ¬ v 49 := u8x3 (d20731 v h) (neg2 b17) b153 (neg2 b33) b79 (neg2 b41) (neg2 b2) b77
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  exact u3x3 h.g23.c3215 (neg2 b115) (neg2 b91) b49

theorem d21088 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 17 ∨ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b80 : v 80 := u4x0 (d21085 v h) (neg2 b17) b153 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b78 : ¬ v 78 := u5x0 (d21086 v h) (neg2 b2) (neg2 b17) b153 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : v 79 := u5x0 (d21087 v h) (neg2 b2) (neg2 b17) b153 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b101 : v 101 := u6x5 (d19319 v h) (neg2 b189) (neg2 b79) b116 b188 b25
  have b33 : v 33 := u6x3 (d17594 v h) b25 b188 b116 (neg2 b189) (neg2 b79)
  have b3 : v 3 := u3x0 (d17105 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b106 : ¬ v 106 := u3x0 h.g22.c3139 (neg2 b82) b35
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  exact u4x4 (d12900 v h) (neg2 b73) b106 (neg2 b101) b110

theorem d21089 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 2 ∨ v 116 ∨ v 188 ∨ ¬ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  exact u4x4 (d19498 v h) b34 b50 (neg2 b158) b2

theorem d21090 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr z))
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b80 : v 80 := u4x0 (d21085 v h) (neg2 b17) b153 b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b2 : ¬ v 2 := u4x0 (d21088 v h) (neg2 b17) b153 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u6x1 (d19319 v h) (neg2 b189) b116 b188 b25 b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b78 : ¬ v 78 := u6x0 (d21089 v h) b2 b116 b188 (neg2 b17) b25
  have b3 : ¬ v 3 := u6x4 (d20589 v h) (neg2 b17) b79 b78 (neg2 b70) b25
  have b34 : ¬ v 34 := u7x1 (d20991 v h) b3 b2 b78 (neg2 b80) (neg2 b17) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b49 : ¬ v 49 := u3x0 (d20383 v h) (neg2 b17) (neg2 b50)
  exact u3x3 h.g23.c3215 (neg2 b115) (neg2 b91) b49

theorem d21091 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b17 : ¬ v 17 := u3x0 (d21090 v h) b153 b25
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b41 : v 41 := u4x2 (d8041 v h) b240 b25 (neg2 b189)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b302 : ¬ v 302 := u3x0 h.g48.c6773 (neg2 b168) b7
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b303 : ¬ v 303 := u2x1 (d16344 v h) (neg2 b189)
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b75 : v 75 := u6x4 (d14793 v h) (neg2 b49) (neg2 b41) b73 b76 (neg2 b33)
  have b26 : ¬ v 26 := u9x0 (d20746 v h) (neg2 b244) b302 (neg2 b75) b17 b303 b68 (neg2 b29) (neg2 b2)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b158 : ¬ v 158 := u3x1 h.g45.c6506 (neg2 b270) b26
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b5 : v 5 := u4x2 (d19528 v h) b35 b51 b153
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b50 : v 50 := u3x2 h.g23.c3256 (neg2 b121) (neg2 b92)
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b42 : ¬ v 42 := u4x1 h.g8.c701 (neg2 b41) (neg2 b49) (neg2 b50)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b85 : v 85 := u5x0 (d17169 v h) (neg2 b163) b161 b162 b160
  exact u3x3 h.g22.c3099 (neg2 b101) (neg2 b85) b42

theorem d21092 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 2 ∨ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b17 : ¬ v 17 := u3x0 (d21090 v h) b153 b25
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b41 : v 41 := u4x2 (d8041 v h) b240 b25 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b367 : ¬ v 367 := u3x0 h.g54.c7308 (neg2 b189) b17
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b79 : ¬ v 79 := u5x0 (d21091 v h) (neg2 b78) (neg2 b2) b153 b25
  have b80 : v 80 := u7x0 (d20726 v h) (neg2 b189) b79 (neg2 b41) (neg2 b78) (neg2 b2) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b67 : ¬ v 67 := u2x1 (d16348 v h) (neg2 b187)
  have b75 : ¬ v 75 := u3x1 h.g28.c3676 (neg2 b187) b17
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b76 : v 76 := u6x3 (d14793 v h) (neg2 b49) (neg2 b41) b73 b75 (neg2 b33)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b248 : v 248 := u5x0 (d16971 v h) b310 (neg2 b74) b311 b309
  have b11 : v 11 := u6x0 (d18335 v h) b311 b275 b310 b274 (neg2 b74)
  have b22 : v 22 := u6x1 (d17074 v h) (neg2 b248) b367 b365 (neg2 b76) b366
  exact u3x3 (d20398 v h) (neg2 b11) (neg2 b22) (neg2 b2)

theorem d21093 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 68 ∨ v 10 ∨ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b70 : ¬ v 70 := u5x2 h.g10.c1093 b3 b10 b67 b68
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  exact u2x2 (d12720 v h) b101 b70

theorem d21094 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 29 ∨ v 355 ∨ v 67 ∨ v 80 ∨ v 78 ∨ ¬ v 41 ∨ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b3 : v 3 := u4x0 (d21093 v h) b68 b10 b67
  have b57 : ¬ v 57 := u6x1 (d17648 v h) (neg2 b41) (neg2 b3) b80 b77 b78
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b95 : v 95 := u8x1 (d20819 v h) (neg2 b116) (neg2 b29) b67 b328 b57 (neg2 b27) (neg2 b163)
  exact u4x4 (d17337 v h) b57 (neg2 b95) b356 b355

theorem d21095 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 78 ∨ ¬ v 2 ∨ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b41 : v 41 := u4x2 (d8041 v h) b240 b25 (neg2 b189)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b34 : ¬ v 34 := u6x0 (d20804 v h) (neg2 b20) b80 b78 (neg2 b2) b77
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b342 : ¬ v 342 := u2x0 h.g52.c7100 b180
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b29 : v 29 := u6x1 (d17031 v h) (neg2 b244) (neg2 b79) b341 b342 b343
  have b116 : ¬ v 116 := u9x0 (d21094 v h) (neg2 b29) b355 b67 b80 b78 (neg2 b41) b17 b25
  have b74 : ¬ v 74 := u4x2 (d17107 v h) b116 b115 b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : v 101 := u3x1 (d12727 v h) b34 (neg2 b82)
  exact u3x3 (d12735 v h) b106 (neg2 b101) (neg2 b111)

theorem d21096 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 80 ∨ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b33 : v 33 := u6x4 (d17590 v h) (neg2 b80) b187 b115 b25 (neg2 b189)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b90 : v 90 := u4x0 (d17216 v h) b188 b187 (neg2 b189)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b49 : v 49 := u4x3 (d17109 v h) b116 b115 (neg2 b90)
  exact u4x4 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d21097 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr z))
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b17 : ¬ v 17 := u3x0 (d21090 v h) b153 b25
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b78 : ¬ v 78 := u4x0 (d21092 v h) (neg2 b2) b153 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u5x0 (d21095 v h) b78 (neg2 b2) b17 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b107 : ¬ v 107 := u4x0 (d21096 v h) (neg2 b80) b17 b25
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : v 115 := u4x1 (d17107 v h) b116 (neg2 b74) b17
  exact u3x3 h.g23.c3213 (neg2 b115) (neg2 b79) b25

theorem d21098 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 310 ∨ v 338 ∨ ¬ v 244 ∨ v 339 ∨ v 311 ∨ v 337 ∨ v 309 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : ¬ v 74 := u6x3 (d16976 v h) (neg2 b244) b21 b310 b311 b309
  have b75 : ¬ v 75 := u6x5 (d17025 v h) (neg2 b244) b21 b337 b338 b339
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  exact u3x3 (d17353 v h) b73 b106 b107

theorem d21099 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr z)
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : ¬ v 17 := u3x0 (d21090 v h) b153 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b2 : ¬ v 2 := u3x0 (d21097 v h) b153 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b8 : v 8 := u3x1 (d12732 v h) b261 (neg2 b168)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b21 : v 21 := u9x0 (d21098 v h) b310 b338 (neg2 b244) b339 b311 b337 b309 b73
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b80 : ¬ v 80 := u6x4 (d17081 v h) (neg2 b244) b29 b371 b369 b370
  have b79 : ¬ v 79 := u6x2 (d17031 v h) (neg2 b244) b29 b341 b342 b343
  have b78 : ¬ v 78 := u8x2 (d18777 v h) b29 (neg2 b244) (neg2 b8) b315 b271 b261 b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  exact u4x4 (d17368 v h) b77 b110 b111 b112

theorem d21100 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr z)
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b153 : v 153 := u2x0 (d21099 v h) b25
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b270 : ¬ v 270 := u3x0 h.g45.c6505 (neg2 b153) b25
  have b272 : v 272 := u4x2 (d17600 v h) b25 b270 (neg2 b189)
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b7 : v 7 := u4x3 (d16910 v h) b274 b275 (neg2 b240)
  have b314 : ¬ v 314 := u3x0 h.g49.c6869 (neg2 b153) b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b248 : v 248 := u5x0 (d16978 v h) b315 (neg2 b78) b314 b313
  have b28 : v 28 := u6x1 (d16982 v h) (neg2 b240) b315 (neg2 b78) b314 b313
  have b11 : v 11 := u4x3 (d16913 v h) b274 b275 (neg2 b248)
  have b30 : v 30 := u3x2 h.g46.c6525 (neg2 b272) (neg2 b248)
  exact u4x4 h.g0.c76 (neg2 b7) (neg2 b11) (neg2 b28) (neg2 b30)

theorem d21101 (v : Nat → Prop) (h : Inputs v) : v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected z
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b189 : v 189 := u2x0 (d21074 v h) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b153 : v 153 := u2x0 (d21099 v h) b25
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b270 : ¬ v 270 := u3x0 h.g45.c6505 (neg2 b153) b25
  have b370 : ¬ v 370 := u3x0 h.g54.c7333 (neg2 b153) b25
  have b272 : v 272 := u4x2 (d17600 v h) b25 b270 (neg2 b189)
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b17 : v 17 := u3x2 h.g45.c6480 (neg2 b267) (neg2 b189)
  have b7 : v 7 := u4x3 (d16910 v h) b274 b275 (neg2 b240)
  have b78 : ¬ v 78 := u2x0 (d21100 v h) b25
  have b80 : v 80 := u5x2 (d21083 v h) (neg2 b3) b78 (neg2 b17) b25
  have b28 : v 28 := u6x1 (d17079 v h) (neg2 b240) b371 b369 (neg2 b80) b370
  have b256 : v 256 := u5x0 (d17076 v h) b371 b369 (neg2 b80) b370
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b32 : v 32 := u3x2 h.g46.c6527 (neg2 b272) (neg2 b256)
  exact u4x4 h.g0.c78 (neg2 b7) (neg2 b15) (neg2 b28) (neg2 b32)

theorem d21102 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 80 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b73 : v 73 := u7x5 (d21030 v h) b26 b79 (neg2 b2) (neg2 b78) b80 b77
  have b20 : ¬ v 20 := u6x2 (d20678 v h) b80 b26 b79 (neg2 b2) b77
  have b74 : ¬ v 74 := u5x2 h.g13.c1445 b20 b77 b79 b80
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b6 : v 6 := u3x2 (d20572 v h) (neg2 b101) b106
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  exact u7x7 (d20456 v h) (neg2 b5) b80 (neg2 b73) (neg2 b69) (neg2 b6) b79 (neg2 b2)

theorem d21103 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 174 ∨ v 210 ∨ ¬ v 29 ∨ v 6 ∨ ¬ v 116 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inl z))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b313 : ¬ v 313 := u3x0 h.g49.c6862 (neg2 b122) b26
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b92 : ¬ v 92 := u4x0 (d20897 v h) (neg2 b121) (neg2 b116) (neg2 b17)
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b230 : ¬ v 230 := u6x1 (d16984 v h) b26 b315 (neg2 b78) b314 b313
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d21104 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 142 ∨ v 178 ∨ v 45 ∨ ¬ v 41 ∨ v 70 ∨ ¬ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b72 : v 72 := u5x4 h.g17.c2228 b42 b45 b70 b47
  exact u7x7 (d16840 v h) (neg2 b72) (neg2 b69) b250 b142 b14 b178 b214

theorem d21105 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 45 ∨ ¬ v 41 ∨ v 6 ∨ ¬ v 84 ∨ v 189 ∨ v 80 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b23 : ¬ v 23 := u8x0 (d21104 v h) b142 b178 b45 (neg2 b41) b70 (neg2 b17) (neg2 b78)
  have b20 : v 20 := u5x0 h.g13.c1451 b77 (neg2 b74) b23 b80
  have b34 : ¬ v 34 := u5x1 (d20912 v h) (neg2 b20) b153 (neg2 b2) b189
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  exact u5x5 h.g37.c4745 b6 b35 b158 b194 b230

theorem d21106 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 6 ∨ ¬ v 116 ∨ v 189 ∨ v 80 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b41 : v 41 := u9x0 (d21103 v h) b174 b210 (neg2 b29) b6 (neg2 b116) (neg2 b79) (neg2 b17) (neg2 b78)
  have b33 : ¬ v 33 := u7x0 (d20916 v h) (neg2 b2) (neg2 b41) b80 (neg2 b17) b189 b77
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b35 : v 35 := u11x0 (d21105 v h) b45 (neg2 b41) b6 (neg2 b84) b189 b80 b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b5 : ¬ v 5 := u6x2 (d17710 v h) (neg2 b29) (neg2 b35) (neg2 b27) b153 b189
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b31 : ¬ v 31 := u4x1 h.g6.c521 (neg2 b27) (neg2 b35) (neg2 b39)
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b23 : ¬ v 23 := u8x0 (d21104 v h) b142 b178 b45 (neg2 b41) b70 (neg2 b17) (neg2 b78)
  have b20 : v 20 := u5x0 h.g13.c1451 b77 (neg2 b74) b23 b80
  have b34 : ¬ v 34 := u5x1 (d20912 v h) (neg2 b20) b153 (neg2 b2) b189
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  exact u5x5 h.g40.c5251 b10 b37 b45 b194 b230

theorem d21107 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d21108 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 101 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b42 : v 42 := u3x2 h.g22.c3099 (neg2 b101) (neg2 b85)
  exact u3x3 (d20384 v h) (neg2 b42) (neg2 b41) (neg2 b17)

theorem d21109 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 6 ∨ v 153 ∨ v 26 ∨ ¬ v 3 ∨ v 85 ∨ ¬ v 29 ∨ ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 17 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b106 : v 106 := u14x0 (d20913 v h) b153 b85 b26 (neg2 b3) (neg2 b84) (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b2) b80 (neg2 b17) b189 (neg2 b6)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  exact u3x3 h.g22.c3138 (neg2 b106) (neg2 b78) b27

theorem d21110 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 189 ∨ v 80 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b6 : v 6 := u9x1 (d21106 v h) (neg2 b29) (neg2 b116) b189 b80 b153 (neg2 b17) (neg2 b2) (neg2 b78)
  exact u13x13 (d21109 v h) (neg2 b84) (neg2 b6) b153 b26 (neg2 b3) b85 (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b2) b80 (neg2 b17) b189

theorem d21111 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 7 ∨ ¬ v 8 ∨ ¬ v 67 ∨ v 5 ∨ v 75 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  exact u4x4 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d21112 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 68 ∨ v 33 ∨ v 34 ∨ v 110 ∨ v 75 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 106 ∨ v 6 ∨ v 189 ∨ ¬ v 29 ∨ v 72 ∨ ¬ v 79 ∨ v 153 ∨ v 112 ∨ ¬ v 69 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b5 : ¬ v 5 := u6x2 (d17710 v h) (neg2 b29) (neg2 b35) (neg2 b27) b153 b189
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b71 : v 71 := u8x7 (d16575 v h) b72 (neg2 b79) b70 b34 (neg2 b27) (neg2 b35) b26
  have b67 : v 67 := u5x3 h.g15.c1825 b33 b37 (neg2 b82) b68
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b76 : v 76 := u8x0 (d21111 v h) (neg2 b7) (neg2 b8) (neg2 b67) b5 b75 b6 (neg2 b69)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b235 : v 235 := u12x1 (d11734 v h) (neg2 b69) b197 b161 b125 b198 b126 b162 b160 b124 b196 b6
  exact u5x5 (d17274 v h) b6 (neg2 b69) (neg2 b235) b233 b234

theorem d21114 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 12 ∨ ¬ v 36 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b11 : ¬ v 11 := u4x1 h.g0.c20 (neg2 b7) (neg2 b8) (neg2 b12)
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  exact u4x4 (d19538 v h) b11 b38 b189 b153

theorem d21115 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 266 ∨ v 132 ∨ ¬ v 88 ∨ v 342 ∨ v 270 ∨ v 197 ∨ v 28 ∨ v 341 ∨ v 196 ∨ v 6 ∨ ¬ v 79 ∨ ¬ v 69 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b230 : v 230 := u5x4 h.g37.c4736 b6 (neg2 b127) b43 b194
  exact u6x6 (d17033 v h) b26 (neg2 b230) (neg2 b79) b341 b342 b343

theorem d21117 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 35 ∨ v 161 ∨ v 160 ∨ v 6 ∨ v 120 ∨ v 26 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  exact u6x6 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b162 b160

theorem d21118 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 41 ∨ v 6 ∨ v 189 ∨ v 80 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b116 : ¬ v 116 := u7x0 (d21110 v h) b189 b80 b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b75 : ¬ v 75 := u5x3 h.g13.c1448 b20 b77 (neg2 b74) b80
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b34 : ¬ v 34 := u5x1 (d20736 v h) (neg2 b23) b153 b189 (neg2 b2)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b33 : ¬ v 33 := u4x2 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b39)
  have b68 : ¬ v 68 := u5x0 (d16820 v h) b13 b250 b178 b214
  have b82 : ¬ v 82 := u18x0 (d21112 v h) b68 b33 b34 b110 b75 b19 (neg2 b27) (neg2 b106) b6 b189 (neg2 b29) b72 (neg2 b79) b153 b112 (neg2 b69) b26
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b37 : v 37 := u5x1 h.g16.c1900 b34 b70 (neg2 b83) b72
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b35 : ¬ v 35 := u4x2 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b37)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b261 : ¬ v 261 := u8x0 (d21117 v h) b35 b161 b160 b6 b120 b26 (neg2 b78)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b131 : ¬ v 131 := u2x0 h.g24.c3316 b84
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b43 : v 43 := u14x0 (d21115 v h) b266 b132 (neg2 b88) b342 b270 b197 b28 b341 b196 b6 (neg2 b79) (neg2 b69) b26
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b38 : ¬ v 38 := u10x6 (d18052 v h) b45 (neg2 b43) (neg2 b88) b153 b67 (neg2 b5) b70 b41 b189
  have b46 : v 46 := u5x2 h.g17.c2159 b41 b45 b67 b68
  have b11 : v 11 := u4x0 (d19538 v h) b38 b189 b153
  exact u4x4 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43) (neg2 b46)

theorem d21119 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 197 ∨ ¬ v 39 ∨ ¬ v 35 ∨ v 66 ∨ v 132 ∨ v 34 ∨ v 28 ∨ v 41 ∨ v 196 ∨ v 6 ∨ ¬ v 29 ∨ ¬ v 79 ∨ v 26 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b31 : ¬ v 31 := u4x1 h.g6.c521 (neg2 b27) (neg2 b35) (neg2 b39)
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b43 : v 43 := u14x0 (d21115 v h) b266 b132 (neg2 b88) b342 b270 b197 b28 b341 b196 b6 (neg2 b79) (neg2 b69) b26
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b47 : ¬ v 47 := u4x3 h.g7.c633 (neg2 b35) (neg2 b39) (neg2 b43)
  exact u5x5 h.g17.c2148 b41 b45 b66 b47 (neg2 b88)

theorem d21120 (v : Nat → Prop) (h : Inputs v) : v 115 ∨ v 33 ∨ v 68 ∨ v 132 ∨ v 34 ∨ v 28 ∨ v 41 ∨ v 6 ∨ v 116 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : ¬ v 115 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b71 : v 71 := u8x7 (d16575 v h) b72 (neg2 b79) b70 b34 (neg2 b27) (neg2 b35) b26
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b158 : ¬ v 158 := u15x0 (d21119 v h) b197 (neg2 b39) (neg2 b35) b66 b132 b34 b28 b41 b196 b6 (neg2 b29) (neg2 b79) b26 (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  exact u5x5 h.g40.c5233 b10 b37 b158 b194 b230

theorem d21121 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 6 ∨ v 189 ∨ v 80 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b116 : ¬ v 116 := u7x0 (d21110 v h) b189 b80 b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b20 : v 20 := u9x0 (d21118 v h) b41 b6 b189 b80 b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b7 : ¬ v 7 := u5x0 (d20465 v h) (neg2 b78) (neg2 b20) (neg2 b25) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b34 : ¬ v 34 := u5x1 (d20912 v h) (neg2 b20) b153 (neg2 b2) b189
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b68 : ¬ v 68 := u7x1 (d16844 v h) b7 (neg2 b78) b238 b202 b28 b166
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b115 : v 115 := u12x0 (d21120 v h) b33 b68 b132 b34 b28 b41 b6 b116 (neg2 b79) (neg2 b17) (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b37 : v 37 := u5x1 h.g16.c1900 b34 b70 (neg2 b83) b72
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b35 : ¬ v 35 := u4x2 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b37)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b261 : ¬ v 261 := u8x0 (d21117 v h) b35 b161 b160 b6 b120 b26 (neg2 b78)
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b43 : v 43 := u14x0 (d21115 v h) b266 b132 (neg2 b88) b342 b270 b197 b28 b341 b196 b6 (neg2 b79) (neg2 b69) b26
  have b71 : v 71 := u7x6 (d16599 v h) (neg2 b43) (neg2 b5) (neg2 b27) (neg2 b29) b72 b70
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b110 : v 110 := u5x3 (d12033 v h) b8 (neg2 b69) b112 (neg2 b71)
  have b66 : v 66 := u5x2 h.g17.c2141 b41 b45 b67 b68
  exact u4x4 (d21025 v h) (neg2 b110) (neg2 b66) (neg2 b74) (neg2 b2)

theorem d21122 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 189 ∨ v 80 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b41 : v 41 := u8x0 (d21121 v h) b6 b189 b80 b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b87 : ¬ v 87 := u5x3 h.g17.c2225 b42 b45 b70 b72
  have b71 : v 71 := u5x3 h.g17.c2222 b42 b45 b70 b72
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b127 : ¬ v 127 := u6x2 (d17115 v h) b6 (neg2 b69) b124 b125 b126
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d21123 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 7 ∨ v 20 ∨ v 41 ∨ v 274 ∨ ¬ v 158 ∨ v 21 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b240 : v 240 := u6x5 (d20434 v h) (neg2 b158) b204 (neg2 b17) b41 b132
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  exact u4x4 (d16910 v h) b274 b275 (neg2 b240) b7

theorem d21124 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 20 ∨ v 41 ∨ v 274 ∨ ¬ v 158 ∨ v 127 ∨ ¬ v 6 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b267 : ¬ v 267 := u8x0 (d21123 v h) b7 b20 b41 b274 (neg2 b158) b21 (neg2 b17)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b162 : v 162 := u6x4 (d17173 v h) b19 (neg2 b73) (neg2 b163) b161 b160
  have b203 : v 203 := u6x2 (d17236 v h) b20 (neg2 b73) b201 (neg2 b204) b202
  have b92 : v 92 := u2x1 h.g29.c3780 (neg2 b203)
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b51 : v 51 := u3x2 h.g26.c3521 (neg2 b162) (neg2 b92)
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d21125 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 35 ∨ v 34 ∨ v 168 ∨ v 20 ∨ ¬ v 158 ∨ ¬ v 5 ∨ v 27 ∨ v 26 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b59 : v 59 := u5x4 h.g38.c4831 b27 b35 b168 (neg2 b199)
  have b58 : v 58 := u5x4 h.g36.c4593 b26 b34 (neg2 b158) b204
  exact u4x4 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58) (neg2 b59)

theorem d21126 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 162 ∨ ¬ v 157 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b51 : v 51 := u3x2 h.g26.c3521 (neg2 b162) (neg2 b92)
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d21127 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 204 ∨ v 203 ∨ ¬ v 79 ∨ v 89 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  exact u5x5 (d17232 v h) b89 b203 b201 (neg2 b204) b202

theorem d21128 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 7 ∨ ¬ v 36 ∨ v 189 ∨ ¬ v 29 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u4x1 h.g0.c75 (neg2 b7) (neg2 b28) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c523 (neg2 b28) (neg2 b29) (neg2 b36)
  exact u4x4 (d19537 v h) b37 b9 b153 b189

theorem d21129 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 203 ∨ v 272 ∨ v 270 ∨ v 131 ∨ v 81 ∨ ¬ v 79 ∨ v 89 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inl z))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b204 : ¬ v 204 := u6x1 (d21127 v h) b28 b203 (neg2 b79) b89 (neg2 b78)
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  exact u4x4 (d17377 v h) b132 b271 b272 b270

theorem d21130 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 34 ∨ ¬ v 36 ∨ v 168 ∨ v 8 ∨ v 20 ∨ v 74 ∨ ¬ v 158 ∨ v 127 ∨ v 131 ∨ v 81 ∨ v 19 ∨ v 27 ∨ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b111 : ¬ v 111 := u3x2 (d12735 v h) b106 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b70 : ¬ v 70 := u3x1 h.g22.c3170 (neg2 b110) b8
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b76 : ¬ v 76 := u10x0 (d20006 v h) b125 b161 b197 (neg2 b73) b160 b124 b196 b19 b85
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b267 : ¬ v 267 := u10x0 (d21125 v h) b35 b34 b168 b20 (neg2 b158) (neg2 b5) b27 b26 (neg2 b2)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b162 : v 162 := u6x4 (d17173 v h) b19 (neg2 b73) (neg2 b163) b161 b160
  have b92 : ¬ v 92 := u5x0 (d21126 v h) (neg2 b162) (neg2 b157) (neg2 b5) (neg2 b2)
  have b203 : ¬ v 203 := u2x0 h.g29.c3780 b92
  have b28 : v 28 := u9x0 (d21129 v h) b203 b272 b270 b131 b81 (neg2 b79) b89 (neg2 b78)
  have b37 : ¬ v 37 := u4x3 h.g6.c523 (neg2 b28) (neg2 b29) (neg2 b36)
  have b75 : v 75 := u5x3 h.g16.c1978 b35 b37 b74 b76
  have b71 : v 71 := u5x3 h.g16.c1897 b34 b37 b70 b72
  have b22 : v 22 := u5x2 h.g13.c1457 b20 b77 (neg2 b75) b80
  have b12 : v 12 := u5x2 h.g12.c1267 b8 b10 (neg2 b71) b80
  exact u4x4 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17) (neg2 b22)

theorem d21131 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 36 ∨ v 168 ∨ v 8 ∨ v 20 ∨ v 74 ∨ v 41 ∨ v 274 ∨ ¬ v 158 ∨ v 127 ∨ v 131 ∨ v 81 ∨ v 19 ∨ v 27 ∨ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b35 : v 35 := u17x0 (d21130 v h) b34 (neg2 b36) b168 b8 b20 b74 (neg2 b158) b127 b131 b81 b19 b27 b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b267 : ¬ v 267 := u8x0 (d21123 v h) b7 b20 b41 b274 (neg2 b158) b21 (neg2 b17)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b51 : v 51 := u5x3 h.g37.c4787 b27 b132 (neg2 b163) b240
  have b50 : v 50 := u5x3 h.g36.c4588 b26 b34 b168 b240
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d21132 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 20 ∨ v 189 ∨ v 80 ∨ v 153 ∨ v 77 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b23 : ¬ v 23 := u5x0 (d20736 v h) (neg2 b34) b153 b189 (neg2 b2)
  have b22 : v 22 := u5x2 h.g13.c1460 b20 b77 b23 b80
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b38 : ¬ v 38 := u3x0 (d20399 v h) (neg2 b22) (neg2 b34)
  exact u4x4 (d19538 v h) b11 b38 b189 b153

theorem d21133 (v : Nat → Prop) (h : Inputs v) : v 267 ∨ v 313 ∨ v 210 ∨ v 20 ∨ ¬ v 157 ∨ v 314 ∨ v 270 ∨ v 127 ∨ ¬ v 5 ∨ ¬ v 73 ∨ v 131 ∨ v 81 ∨ v 19 ∨ v 27 ∨ v 21 ∨ ¬ v 29 ∨ ¬ v 79 ∨ v 89 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : ¬ v 267 := fun z => rejected (Or.inl z)
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inl z))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b162 : v 162 := u6x4 (d17173 v h) b19 (neg2 b73) (neg2 b163) b161 b160
  have b92 : ¬ v 92 := u5x0 (d21126 v h) (neg2 b162) (neg2 b157) (neg2 b5) (neg2 b2)
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b203 : ¬ v 203 := u2x0 h.g29.c3780 b92
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b28 : v 28 := u9x0 (d21129 v h) b203 b272 b270 b131 b81 (neg2 b79) b89 (neg2 b78)
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b235 : ¬ v 235 := u6x1 (d16980 v h) b27 b315 (neg2 b78) b314 b313
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  exact u4x4 h.g6.c551 (neg2 b28) (neg2 b29) (neg2 b44) (neg2 b45)

theorem d21134 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 74 ∨ v 41 ∨ v 189 ∨ v 80 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b6 : v 6 := u7x0 (d21122 v h) b189 b80 b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b84 : ¬ v 84 := u13x0 (d21109 v h) (neg2 b6) b153 b26 (neg2 b3) b85 (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b2) b80 (neg2 b17) b189
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b33 : ¬ v 33 := u7x3 (d17672 v h) b153 b80 b77 (neg2 b6) b189 (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b111 : ¬ v 111 := u3x2 (d12735 v h) b106 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b131 : ¬ v 131 := u2x0 h.g24.c3316 b84
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b8 : ¬ v 8 := u11x0 (d21124 v h) b20 b41 b274 (neg2 b158) b127 (neg2 b6) (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b70 : ¬ v 70 := u3x1 h.g22.c3170 (neg2 b110) b8
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b34 : ¬ v 34 := u7x0 (d21132 v h) b20 b189 b80 b153 b77 (neg2 b2)
  have b36 : ¬ v 36 := u18x1 (d21131 v h) b34 b168 b8 b20 b74 b41 b274 (neg2 b158) b127 b131 b81 b19 b27 b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b82 : ¬ v 82 := u3x1 h.g22.c3172 (neg2 b110) b36
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b37 : v 37 := u5x1 h.g16.c1900 b34 b70 (neg2 b83) b72
  have b38 : v 38 := u5x2 h.g17.c2026 b36 b77 (neg2 b83) b80
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b30 : ¬ v 30 := u4x1 h.g6.c527 (neg2 b29) (neg2 b37) (neg2 b38)
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b267 : v 267 := u20x0 (d21133 v h) b313 b210 b20 (neg2 b157) b314 b270 b127 (neg2 b5) (neg2 b73) b131 b81 b19 b27 b21 (neg2 b29) (neg2 b79) b89 (neg2 b2) (neg2 b78)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b248 : v 248 := u5x0 (d16978 v h) b315 (neg2 b78) b314 b313
  exact u6x6 (d17030 v h) (neg2 b248) b30 (neg2 b79) b341 b342 b343

theorem d21135 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 35 ∨ v 168 ∨ v 7 ∨ v 274 ∨ v 27 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b240 : v 240 := u5x4 h.g38.c4829 b27 b35 b168 (neg2 b199)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  exact u4x4 (d16910 v h) b274 b275 (neg2 b240) b7

theorem d21136 (v : Nat → Prop) (h : Inputs v) : v 267 ∨ v 28 ∨ ¬ v 157 ∨ v 270 ∨ v 127 ∨ ¬ v 5 ∨ ¬ v 73 ∨ v 131 ∨ v 81 ∨ v 161 ∨ v 160 ∨ v 19 ∨ ¬ v 79 ∨ v 89 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : ¬ v 267 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b203 : v 203 := u9x1 (d21129 v h) b28 b272 b270 b131 b81 (neg2 b79) b89 (neg2 b78)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b92 : v 92 := u2x1 h.g29.c3780 (neg2 b203)
  have b162 : v 162 := u6x4 (d17173 v h) b19 (neg2 b73) (neg2 b163) b161 b160
  exact u5x5 (d21126 v h) (neg2 b92) (neg2 b162) (neg2 b157) (neg2 b5) (neg2 b2)

theorem d21137 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 261 ∨ v 127 ∨ v 131 ∨ v 81 ∨ v 19 ∨ v 27 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b7 : ¬ v 7 := u5x0 (d20465 v h) (neg2 b78) (neg2 b20) (neg2 b25) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b267 : v 267 := u16x0 (d21136 v h) b28 (neg2 b157) b270 b127 (neg2 b5) (neg2 b73) b131 b81 b161 b160 b19 (neg2 b79) b89 (neg2 b2) (neg2 b78)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b240 : v 240 := u5x4 h.g37.c4775 b27 b132 b168 (neg2 b199)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  exact u4x4 (d16910 v h) b274 b275 (neg2 b240) b7

theorem d21138 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 80 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b6 : v 6 := u7x0 (d21122 v h) b189 b80 b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b33 : ¬ v 33 := u7x3 (d17672 v h) b153 b80 b77 (neg2 b6) b189 (neg2 b3)
  have b84 : ¬ v 84 := u13x0 (d21109 v h) (neg2 b6) b153 b26 (neg2 b3) b85 (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b2) b80 (neg2 b17) b189
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b131 : ¬ v 131 := u2x0 h.g24.c3316 b84
  have b111 : ¬ v 111 := u3x2 (d12735 v h) b106 (neg2 b101)
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b20 : ¬ v 20 := u11x0 (d21137 v h) b261 b127 b131 b81 b19 b27 (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b74 : ¬ v 74 := u3x1 h.g22.c3171 (neg2 b110) b20
  have b41 : v 41 := u9x2 (d21134 v h) b20 b74 b189 b80 b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d21139 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 13 ∨ ¬ v 23 ∨ ¬ v 189 ∨ v 10 ∨ v 156 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b252 : ¬ v 252 := u4x2 (d16912 v h) b274 b275 b13
  have b91 : ¬ v 91 := u4x1 (d17048 v h) b252 b351 b352
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b187 : ¬ v 187 := u2x0 h.g28.c3673 b91
  have b215 : v 215 := u4x3 (d17256 v h) b89 (neg2 b216) b214
  have b39 : v 39 := u4x1 (d19567 v h) b13 b153 (neg2 b216)
  have b47 : v 47 := u3x2 h.g30.c3861 (neg2 b215) (neg2 b88)
  have b33 : ¬ v 33 := u4x2 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b39)
  have b34 : ¬ v 34 := u3x2 (d20400 v h) (neg2 b39) (neg2 b23)
  have b41 : ¬ v 41 := u4x2 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b47)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b188 : ¬ v 188 := u3x0 h.g28.c3687 (neg2 b88) b41
  have b83 : ¬ v 83 := u4x1 (d17034 v h) b252 b346 b345
  have b82 : ¬ v 82 := u5x1 (d17221 v h) b33 b188 b187 (neg2 b189)
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d21140 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 6 ∨ v 80 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b189 : v 189 := u6x0 (d21138 v h) b80 b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b261 : v 261 := u9x0 (d21139 v h) b13 (neg2 b23) (neg2 b189) b10 b156 b153 (neg2 b17) (neg2 b78)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b39 : v 39 := u6x5 (d11343 v h) (neg2 b84) b250 b214 b178 b13
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b34 : ¬ v 34 := u3x2 (d20400 v h) (neg2 b39) (neg2 b23)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b37 : v 37 := u5x1 h.g40.c5234 b10 b158 b194 (neg2 b244)
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d21141 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ ¬ v 20 ∨ v 6 ∨ ¬ v 189 ∨ ¬ v 79 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b7 : ¬ v 7 := u5x0 (d20465 v h) (neg2 b78) (neg2 b20) (neg2 b25) (neg2 b17)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b336 : ¬ v 336 := u3x0 h.g51.c7055 (neg2 b244) b10
  have b204 : v 204 := u5x3 h.g35.c4537 b26 b132 (neg2 b158) b240
  have b194 : ¬ v 194 := u5x3 h.g36.c4540 b26 b132 (neg2 b158) b240
  have b203 : v 203 := u6x2 (d21127 v h) b28 (neg2 b204) (neg2 b79) b89 (neg2 b78)
  have b36 : v 36 := u4x1 (d19566 v h) b7 (neg2 b204) b153
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b44 : v 44 := u3x2 h.g29.c3786 (neg2 b203) (neg2 b88)
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b41 : ¬ v 41 := u4x2 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b44)
  have b71 : v 71 := u6x4 (d20427 v h) (neg2 b44) (neg2 b20) (neg2 b36) b70 b72
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b333 : v 333 := u6x5 (d17016 v h) b4 (neg2 b158) (neg2 b71) b335 b336
  have b230 : ¬ v 230 := u7x0 (d10106 v h) (neg2 b189) b33 b345 b317 b373 b34
  have b45 : v 45 := u5x1 (d17094 v h) (neg2 b244) (neg2 b88) b376 b377
  have b122 : ¬ v 122 := u3x1 h.g51.c7028 (neg2 b333) b4
  have b43 : v 43 := u5x2 h.g36.c4709 b6 b122 b194 b230
  exact u4x4 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d21142 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 240 ∨ ¬ v 84 ∨ v 7 ∨ ¬ v 20 ∨ v 156 ∨ v 153 ∨ v 26 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b204 : v 204 := u5x3 h.g35.c4537 b26 b132 (neg2 b158) b240
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b36 : v 36 := u4x1 (d19566 v h) b7 (neg2 b204) b153
  exact u3x3 (d20414 v h) (neg2 b36) (neg2 b20) (neg2 b34)

theorem d21143 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 158 ∨ ¬ v 244 ∨ ¬ v 84 ∨ v 6 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b37 : v 37 := u5x1 h.g40.c5234 b10 b158 b194 (neg2 b244)
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d21144 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 80 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b189 : v 189 := u6x0 (d21138 v h) b80 b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b20 : v 20 := u7x0 (d21140 v h) b6 b80 b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b7 : ¬ v 7 := u5x0 (d20465 v h) (neg2 b78) (neg2 b20) (neg2 b25) (neg2 b17)
  have b261 : v 261 := u8x0 (d21141 v h) (neg2 b20) b6 (neg2 b189) (neg2 b79) b153 (neg2 b17) (neg2 b78)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b158 : ¬ v 158 := u9x0 (d21142 v h) b240 (neg2 b84) b7 (neg2 b20) b156 b153 b26 (neg2 b78)
  have b34 : v 34 := u8x0 (d21143 v h) b158 (neg2 b244) (neg2 b84) b6 (neg2 b79) (neg2 b17) (neg2 b78)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b204 : ¬ v 204 := u4x2 (d19566 v h) b7 b36 b153
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b168 : v 168 := u5x2 h.g36.c4555 b26 (neg2 b122) b204 b240
  exact u6x6 (d20892 v h) b28 (neg2 b168) b167 (neg2 b78) (neg2 b79) b85

theorem d21145 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 274 ∨ ¬ v 158 ∨ v 20 ∨ v 19 ∨ v 27 ∨ v 275 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b37 : v 37 := u5x1 h.g40.c5314 b21 b163 b199 b235
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b127 : v 127 := u6x3 (d20430 v h) (neg2 b37) b235 (neg2 b36) b199 (neg2 b34)
  have b132 : ¬ v 132 := u5x1 h.g39.c5043 b20 b163 b199 b235
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b126 : v 126 := u6x5 (d17117 v h) b19 (neg2 b73) (neg2 b127) b124 b125
  have b271 : v 271 := u5x2 (d17379 v h) (neg2 b127) b27 b272 b270
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b203 : v 203 := u6x2 (d21127 v h) b28 (neg2 b204) (neg2 b79) b89 (neg2 b78)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b92 : v 92 := u2x1 h.g29.c3780 (neg2 b203)
  exact u3x3 h.g24.c3289 (neg2 b126) (neg2 b92) b51

theorem d21146 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 168 ∨ v 8 ∨ v 34 ∨ v 274 ∨ ¬ v 158 ∨ v 20 ∨ v 19 ∨ v 27 ∨ ¬ v 189 ∨ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b111 : ¬ v 111 := u3x2 (d12735 v h) b106 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b70 : ¬ v 70 := u3x1 h.g22.c3170 (neg2 b110) b8
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b84 : ¬ v 84 := u11x0 (d21145 v h) b274 (neg2 b158) b20 b19 b27 b275 (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b131 : ¬ v 131 := u2x0 h.g24.c3316 b84
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b74 : ¬ v 74 := u3x1 h.g22.c3171 (neg2 b110) b20
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b36 : ¬ v 36 := u18x1 (d21131 v h) b34 b168 b8 b20 b74 b41 b274 (neg2 b158) b127 b131 b81 b19 b27 b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b45 : v 45 := u5x1 (d17094 v h) (neg2 b244) (neg2 b88) b376 b377
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b82 : ¬ v 82 := u3x1 h.g22.c3172 (neg2 b110) b36
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b37 : v 37 := u5x1 h.g16.c1900 b34 b70 (neg2 b83) b72
  have b38 : v 38 := u5x2 h.g17.c2026 b36 b77 (neg2 b83) b80
  have b33 : ¬ v 33 := u4x2 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b37)
  have b30 : ¬ v 30 := u4x1 h.g6.c527 (neg2 b29) (neg2 b37) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b40 : v 40 := u5x1 (d17037 v h) (neg2 b256) (neg2 b83) b346 b345
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b32 : ¬ v 32 := u4x1 h.g6.c529 (neg2 b29) (neg2 b37) (neg2 b40)
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  exact u6x6 (d16981 v h) (neg2 b256) b32 b315 (neg2 b78) b314 b313

theorem d21147 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 122 ∨ ¬ v 244 ∨ ¬ v 88 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b194 : v 194 := u5x3 h.g40.c5198 b10 b122 b45 (neg2 b244)
  exact u6x6 (d16900 v h) b26 (neg2 b78) (neg2 b194) b190 b192 b193

theorem d21148 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 346 ∨ v 40 ∨ v 24 ∨ ¬ v 34 ∨ ¬ v 256 ∨ v 84 ∨ v 261 ∨ v 20 ∨ ¬ v 110 ∨ v 21 ∨ v 80 ∨ ¬ v 3 ∨ v 77 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b82 : ¬ v 82 := u3x1 h.g22.c3172 (neg2 b110) b36
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b38 : v 38 := u5x2 h.g17.c2026 b36 b77 (neg2 b83) b80
  have b345 : v 345 := u5x4 (d17037 v h) (neg2 b256) b40 (neg2 b83) b346
  have b22 : ¬ v 22 := u3x1 (d20399 v h) (neg2 b38) (neg2 b34)
  have b180 : v 180 := u2x1 h.g52.c7125 (neg2 b345)
  have b23 : v 23 := u5x3 h.g13.c1516 b20 b21 b22 b24
  have b14 : v 14 := u3x1 (d12719 v h) (neg2 b180) b261
  exact u4x4 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d21149 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ ¬ v 158 ∨ v 20 ∨ ¬ v 6 ∨ ¬ v 189 ∨ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b111 : ¬ v 111 := u3x2 (d12735 v h) b106 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b84 : ¬ v 84 := u11x0 (d21145 v h) b274 (neg2 b158) b20 b19 b27 b275 (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b41 : ¬ v 41 := u7x0 (d21147 v h) b122 (neg2 b244) (neg2 b88) (neg2 b79) (neg2 b17) (neg2 b78)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b8 : ¬ v 8 := u11x0 (d21124 v h) b20 b41 b274 (neg2 b158) b127 (neg2 b6) (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b34 : v 34 := u14x3 (d21146 v h) b41 b168 b8 b274 (neg2 b158) b20 b19 b27 (neg2 b189) b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b24 : ¬ v 24 := u3x1 (d20393 v h) (neg2 b2) (neg2 b15)
  have b40 : ¬ v 40 := u4x3 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b34)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b36 : v 36 := u15x0 (d21148 v h) b346 b40 b24 (neg2 b34) (neg2 b256) b84 b261 b20 (neg2 b110) b21 b80 (neg2 b3) b77 (neg2 b17)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d21150 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 20 ∨ ¬ v 6 ∨ ¬ v 189 ∨ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b261 : v 261 := u9x0 (d21149 v h) (neg2 b158) b20 (neg2 b6) (neg2 b189) b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b274 : v 274 := u11x1 (d21145 v h) (neg2 b84) (neg2 b158) b20 b19 b27 b275 (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b172 : ¬ v 172 := u6x2 (d15085 v h) (neg2 b29) (neg2 b271) (neg2 b3) (neg2 b25) (neg2 b17)
  exact u2x2 h.g46.c6537 (neg2 b274) b172

theorem d21151 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b184 : v 184 := u6x3 (d18435 v h) (neg2 b79) b15 b218 b254 b32
  exact u4x4 (d17209 v h) b15 (neg2 b184) b182 b183

theorem d21152 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 244 ∨ v 158 ∨ v 16 ∨ ¬ v 73 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b37 : v 37 := u5x1 h.g40.c5234 b10 b158 b194 (neg2 b244)
  exact u11x11 (d20894 v h) b16 (neg2 b37) (neg2 b73) b230 b194 b158 (neg2 b69) (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b2)

theorem d21153 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 158 ∨ v 20 ∨ v 16 ∨ ¬ v 5 ∨ ¬ v 73 ∨ v 161 ∨ v 233 ∨ v 197 ∨ v 125 ∨ v 196 ∨ v 160 ∨ v 124 ∨ v 19 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b34 : v 34 := u9x0 (d21152 v h) (neg2 b244) b158 b16 (neg2 b73) (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b37 : v 37 := u5x1 h.g40.c5315 b21 b163 b199 (neg2 b244)
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b127 : v 127 := u5x1 h.g40.c5261 b21 b163 b199 (neg2 b244)
  have b271 : ¬ v 271 := u3x0 (d12734 v h) b266 (neg2 b261)
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b126 : v 126 := u6x5 (d17117 v h) b19 (neg2 b73) (neg2 b127) b124 b125
  have b270 : v 270 := u5x4 (d17383 v h) b26 (neg2 b122) b271 b272
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b167 : v 167 := u6x3 (d17180 v h) b20 (neg2 b73) (neg2 b168) b165 b166
  have b88 : v 88 := u2x1 h.g26.c3548 (neg2 b167)
  have b42 : v 42 := u3x2 h.g23.c3255 (neg2 b121) (neg2 b88)
  have b43 : v 43 := u3x2 h.g24.c3288 (neg2 b126) (neg2 b88)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d21154 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 194 ∨ v 158 ∨ v 16 ∨ ¬ v 73 ∨ ¬ v 29 ∨ ¬ v 79 ∨ ¬ v 69 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  exact u11x11 (d20894 v h) b16 (neg2 b37) (neg2 b73) b230 b194 b158 (neg2 b69) (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b2)

theorem d21155 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 6 ∨ ¬ v 189 ∨ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b16 : ¬ v 16 := u6x0 (d21151 v h) (neg2 b5) (neg2 b6) (neg2 b79) (neg2 b3) (neg2 b78)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b158 : ¬ v 158 := u8x0 (d21150 v h) b20 (neg2 b6) (neg2 b189) b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b136 : ¬ v 136 := u3x1 h.g45.c6434 (neg2 b261) b10
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b244 : ¬ v 244 := u18x0 (d21153 v h) b158 b20 b16 (neg2 b5) (neg2 b73) b161 b233 b197 b125 b196 b160 b124 b19 (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b280 : ¬ v 280 := u2x0 h.g46.c6586 b244
  have b274 : v 274 := u3x1 (d16908 v h) b244 b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b271 : ¬ v 271 := u6x1 (d15085 v h) (neg2 b29) (neg2 b172) (neg2 b3) (neg2 b25) (neg2 b17)
  have b270 : v 270 := u5x4 (d17383 v h) b26 (neg2 b122) b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b282 : ¬ v 282 := u3x0 h.g46.c6607 (neg2 b168) b20
  have b7 : v 7 := u3x2 h.g46.c6541 (neg2 b274) (neg2 b168)
  have b283 : v 283 := u5x3 (d16922 v h) b244 (neg2 b73) b282 b281
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b199 : ¬ v 199 := u3x1 h.g47.c6614 (neg2 b283) b19
  have b204 : ¬ v 204 := u3x1 h.g47.c6615 (neg2 b283) b20
  have b279 : v 279 := u6x2 (d16920 v h) b8 (neg2 b168) (neg2 b69) b277 b280
  have b194 : ¬ v 194 := u3x1 h.g46.c6580 (neg2 b279) b4
  have b230 : v 230 := u10x0 (d21154 v h) b194 b158 b16 (neg2 b73) (neg2 b29) (neg2 b79) (neg2 b69) (neg2 b2) (neg2 b78)
  have b229 : v 229 := u6x5 (d16907 v h) b26 (neg2 b78) b226 (neg2 b230) b228
  have b42 : v 42 := u5x2 h.g36.c4574 b26 (neg2 b122) b204 (neg2 b230)
  have b34 : v 34 := u3x2 h.g31.c3951 (neg2 b229) (neg2 b84)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b235 : ¬ v 235 := u5x4 h.g38.c4845 b27 b35 b43 b204
  exact u5x5 h.g39.c5088 b20 b36 b44 b199 b235

theorem d21156 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 158 ∨ v 238 ∨ v 237 ∨ v 7 ∨ ¬ v 20 ∨ v 156 ∨ v 153 ∨ v 26 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b240 : v 240 := u9x1 (d21142 v h) (neg2 b158) (neg2 b84) b7 (neg2 b20) b156 b153 b26 (neg2 b78)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b239 : v 239 := u5x2 (d17281 v h) b7 (neg2 b240) b238 b237
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  exact u3x3 h.g32.c4017 (neg2 b239) (neg2 b84) b36

theorem d21157 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 101 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b34 : v 34 := u3x2 h.g22.c3098 (neg2 b101) (neg2 b81)
  exact u3x3 (d20385 v h) (neg2 b17) (neg2 b34) (neg2 b33)

theorem d21158 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 20 ∨ v 19 ∨ v 27 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b131 : ¬ v 131 := u2x0 h.g24.c3316 b84
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u11x11 (d21137 v h) (neg2 b20) b261 b127 b131 b81 b19 b27 (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)

end Cached8101.EightSquare
