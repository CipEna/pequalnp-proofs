import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup20

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d14216 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 68 ∨ ¬ v 17 ∨ v 11 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b19 : ¬ v 19 := u6x0 (d14215 v h) b68 (neg2 b17) b67 (neg2 b57) (neg2 b1)
  have b73 : ¬ v 73 := u7x1 (d14214 v h) b19 b68 (neg2 b17) b11 (neg2 b57) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b198 : ¬ v 198 := u8x0 (d14210 v h) b5 b19 b68 (neg2 b17) b11 (neg2 b57) (neg2 b1)
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b74 : ¬ v 74 := u3x1 h.g28.c3734 (neg2 b196) b19
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b35 : v 35 := u9x0 (d14213 v h) (neg2 b50) b74 b5 b68 (neg2 b17) b11 (neg2 b57) (neg2 b1)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b33 : v 33 := u7x5 (d8760 v h) b68 b66 b67 b3 (neg2 b6) (neg2 b35)
  have b59 : ¬ v 59 := u7x1 (d14209 v h) (neg2 b35) (neg2 b6) b68 b67 (neg2 b57) (neg2 b1)
  have b25 : ¬ v 25 := u4x3 (d11564 v h) (neg2 b57) b73 (neg2 b33)
  have b64 : v 64 := u5x4 h.g21.c2961 b59 b61 b74 b63
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b24 : ¬ v 24 := u4x1 h.g5.c483 (neg2 b17) (neg2 b57) (neg2 b64)
  have b27 : ¬ v 27 := u4x2 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b29)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b78 : ¬ v 78 := u3x1 h.g28.c3735 (neg2 b196) b27
  have b20 : v 20 := u5x0 h.g13.c1438 b77 b78 b79 b24
  have b7 : v 7 := u4x1 (d7918 v h) b79 b15 b11
  exact u4x4 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17) (neg2 b20)

theorem d14217 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 68 ∨ v 67 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43)
  exact u5x5 h.g17.c2141 b41 b45 b66 b67 b68

theorem d14218 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 17 ∨ v 11 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b19 : ¬ v 19 := u6x0 (d14215 v h) b68 (neg2 b17) b67 (neg2 b57) (neg2 b1)
  have b73 : ¬ v 73 := u7x1 (d14214 v h) b19 b68 (neg2 b17) b11 (neg2 b57) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b5 : v 5 := u6x0 (d14216 v h) b68 (neg2 b17) b11 (neg2 b57) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b35 : ¬ v 35 := u6x0 (d14205 v h) (neg2 b6) (neg2 b5) b68 b67 (neg2 b1)
  have b43 : ¬ v 43 := u6x0 (d14217 v h) (neg2 b5) (neg2 b6) b68 b67 (neg2 b1)
  have b27 : v 27 := u5x0 h.g38.c4849 b35 b43 (neg2 b199) b59
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  exact u5x5 h.g13.c1572 b25 b29 b66 b67 b68

theorem d14219 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 10 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 12 ∨ ¬ v 4 ∨ ¬ v 13 ∨ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b27)
  have b30 : ¬ v 30 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27)
  exact u5x5 h.g14.c1677 b26 b29 b30 b31 b72

theorem d14220 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 6 ∨ v 35 ∨ v 59 ∨ ¬ v 5 ∨ ¬ v 12 ∨ ¬ v 4 ∨ ¬ v 13 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b27 : ¬ v 27 := u8x0 (d14219 v h) (neg2 b10) (neg2 b6) (neg2 b5) (neg2 b12) (neg2 b4) (neg2 b13) b72
  have b43 : v 43 := u5x2 h.g38.c4849 b27 b35 (neg2 b199) b59
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g3.c296 (neg2 b6) (neg2 b12) (neg2 b43)
  exact u5x5 h.g18.c2246 b42 b45 b46 b47 b72

theorem d14221 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 35 ∨ v 59 ∨ ¬ v 5 ∨ ¬ v 12 ∨ ¬ v 4 ∨ ¬ v 17 ∨ v 63 ∨ ¬ v 13 ∨ ¬ v 71 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b10 : ¬ v 10 := u9x0 (d14220 v h) (neg2 b6) b35 b59 (neg2 b5) (neg2 b12) (neg2 b4) (neg2 b13) (neg2 b1)
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b134 : ¬ v 134 := u3x0 h.g24.c3335 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b170 : ¬ v 170 := u3x0 h.g26.c3567 (neg2 b71) b10
  have b16 : v 16 := u5x4 h.g10.c1098 b3 b10 (neg2 b70) (neg2 b71)
  have b9 : v 9 := u5x1 (d13976 v h) b10 (neg2 b71) b3 b2
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b76 : ¬ v 76 := u10x0 (d12090 v h) b242 b170 b206 b134 b169 b205 b241 b133 b21
  have b74 : v 74 := u5x2 h.g21.c2959 b59 b61 b63 b76
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b24 : v 24 := u4x0 (d10805 v h) (neg2 b74) (neg2 b75) b15
  exact u4x4 h.g2.c209 (neg2 b4) (neg2 b16) (neg2 b18) (neg2 b24)

theorem d14222 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 19 ∨ ¬ v 5 ∨ v 23 ∨ v 63 ∨ ¬ v 13 ∨ ¬ v 71 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b195 : v 195 := u9x2 (d14204 v h) b6 (neg2 b5) b197 b23 b63 (neg2 b13) (neg2 b71) (neg2 b1)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  exact u3x3 h.g28.c3726 (neg2 b195) (neg2 b73) b19

theorem d14223 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 17 ∨ v 11 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b68 : v 68 := u5x0 (d14218 v h) (neg2 b17) b11 (neg2 b57) (neg2 b1)
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b4 : v 4 := u4x1 (d13565 v h) (neg2 b68) b11 b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b6 : v 6 := u8x0 (d14222 v h) b19 (neg2 b5) b23 b63 (neg2 b13) (neg2 b71) (neg2 b1)
  have b35 : v 35 := u11x1 (d14221 v h) (neg2 b6) b59 (neg2 b5) (neg2 b12) (neg2 b4) (neg2 b17) b63 (neg2 b13) (neg2 b71) (neg2 b1)
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35)
  exact u5x5 h.g15.c1867 b34 b69 b38 b39 b72

theorem d14224 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 11 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b68 : v 68 := u5x0 (d14218 v h) (neg2 b17) b11 (neg2 b57) (neg2 b1)
  have b4 : v 4 := u4x1 (d13565 v h) (neg2 b68) b11 b2
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b5 : ¬ v 5 := u5x0 (d14223 v h) (neg2 b17) b11 (neg2 b57) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b22 : v 22 := u5x1 (d8301 v h) b11 b209 (neg2 b68) b5
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b62 : ¬ v 62 := u4x3 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57)
  have b19 : ¬ v 19 := u4x2 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b22)
  have b18 : ¬ v 18 := u4x2 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b22)
  have b58 : v 58 := u5x0 h.g21.c2896 b61 b62 b63 b72
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b64 : v 64 := u5x4 h.g21.c2961 b59 b61 b74 b63
  have b94 : ¬ v 94 := u3x1 h.g28.c3738 (neg2 b196) b59
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c349 (neg2 b4) (neg2 b58) (neg2 b64)
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b145 : ¬ v 145 := u2x0 (d7944 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  exact u7x7 (d13453 v h) (neg2 b71) b145 b217 b16 b253 b254 b2

theorem d14225 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 6 ∨ v 63 ∨ ¬ v 13 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35)
  have b39 : v 39 := u5x3 h.g15.c1867 b34 b69 b38 b72
  have b33 : ¬ v 33 := u4x2 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b47 : v 47 := u5x2 h.g43.c5849 b14 b122 b194 b63
  exact u4x4 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41) (neg2 b47)

theorem d14226 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ v 5 ∨ ¬ v 6 ∨ v 63 ∨ ¬ v 13 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b35 : ¬ v 35 := u7x0 (d14225 v h) (neg2 b4) (neg2 b12) (neg2 b6) b63 (neg2 b13) (neg2 b1)
  have b59 : v 59 := u5x4 h.g36.c4669 b5 b35 b153 (neg2 b199)
  have b58 : ¬ v 58 := u4x2 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b59)
  have b62 : ¬ v 62 := u4x3 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b59)
  exact u5x5 h.g21.c2896 b58 b61 b62 b63 b72

theorem d14227 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 5 ∨ v 17 ∨ v 63 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b4 : ¬ v 4 := u7x0 (d14226 v h) (neg2 b12) b5 (neg2 b6) b63 (neg2 b13) (neg2 b1)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b68 : ¬ v 68 := u4x0 (d13565 v h) b4 b11 b2
  have b10 : v 10 := u6x1 (d13535 v h) b4 b3 b155 b11 b2
  have b19 : ¬ v 19 := u7x2 (d14192 v h) b68 b67 b17 b5 (neg2 b6) (neg2 b1)
  have b9 : v 9 := u8x0 (d13483 v h) b3 b4 b5 (neg2 b6) (neg2 b10) b11 (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b189 : ¬ v 189 := u5x0 (d11161 v h) b14 (neg2 b71) b306 b3
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b225 : v 225 := u8x0 (d10695 v h) (neg2 b12) b11 b189 (neg2 b6) b5 b153 (neg2 b199)
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  exact u3x3 h.g51.c7084 (neg2 b340) (neg2 b225) b17

theorem d14228 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 12 ∨ v 63 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b41 : v 41 := u6x1 (d11220 v h) (neg2 b71) b4 b122 b3 b12
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b14 : ¬ v 14 := u7x2 (d13968 v h) b4 (neg2 b41) b12 b11 b3 (neg2 b1)
  exact u5x5 h.g43.c5849 b14 b122 b47 b194 b63

theorem d14229 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 17 ∨ v 63 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b12 : ¬ v 12 := u6x0 (d14227 v h) b5 b17 b63 b11 (neg2 b1)
  have b68 : ¬ v 68 := u4x0 (d13560 v h) b12 b11 b2
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b19 : ¬ v 19 := u7x2 (d14192 v h) b68 b67 b17 b5 (neg2 b6) (neg2 b1)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b4 : v 4 := u5x0 (d14228 v h) b12 b63 b11 (neg2 b1)
  have b18 : ¬ v 18 := u4x2 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b21)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b225 : ¬ v 225 := u8x4 (d10705 v h) b18 b311 b367 b339 b17 b5 (neg2 b158)
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  exact u4x4 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34) (neg2 b35)

theorem d14230 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 63 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b68 : ¬ v 68 := u4x0 (d13560 v h) b12 b11 b2
  have b4 : v 4 := u5x0 (d14228 v h) b12 b63 b11 (neg2 b1)
  have b10 : v 10 := u5x1 h.g10.c1108 b3 b12 b14 b68
  have b225 : ¬ v 225 := u5x0 (d11164 v h) b334 (neg2 b71) b3 b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b189 : ¬ v 189 := u5x0 (d11161 v h) b14 (neg2 b71) b306 b3
  have b37 : v 37 := u5x1 h.g39.c5154 b9 b153 b189 b61
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d14231 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 225 ∨ ¬ v 4 ∨ ¬ v 12 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34) (neg2 b38)

theorem d14232 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 14 ∨ v 17 ∨ ¬ v 71 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b306 : v 306 := u5x3 (d11161 v h) (neg2 b189) b14 (neg2 b71) b3
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  exact u5x5 (d12744 v h) (neg2 b306) (neg2 b266) b261 (neg2 b18) (neg2 b158)

theorem d14233 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 189 ∨ ¬ v 12 ∨ v 14 ∨ ¬ v 6 ∨ v 63 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b225 : v 225 := u6x1 (d14231 v h) b189 (neg2 b4) (neg2 b12) b11 (neg2 b1)
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b41 : v 41 := u6x3 (d10728 v h) (neg2 b225) (neg2 b6) (neg2 b4) b3 (neg2 b199)
  have b335 : v 335 := u5x3 h.g51.c7058 (neg2 b71) b333 b334 b336
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b216 : v 216 := u2x1 h.g51.c7042 (neg2 b335)
  exact u5x5 h.g43.c5852 b14 b122 b47 (neg2 b216) b63

theorem d14234 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b17 : ¬ v 17 := u4x0 (d14224 v h) b11 (neg2 b57) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b5 : v 5 := u5x0 (d14229 v h) b17 b63 b11 (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b12 : v 12 := u6x0 (d14230 v h) (neg2 b5) (neg2 b6) b63 b11 (neg2 b1)
  have b189 : ¬ v 189 := u5x0 (d14232 v h) b14 b17 (neg2 b71) (neg2 b1)
  have b4 : ¬ v 4 := u8x0 (d14233 v h) b189 (neg2 b12) b14 (neg2 b6) b63 b11 (neg2 b1)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b68 : ¬ v 68 := u4x0 (d13565 v h) b4 b11 b2
  have b10 : v 10 := u6x1 (d13535 v h) b4 b3 b155 b11 b2
  have b27 : ¬ v 27 := u8x0 (d13480 v h) b4 b155 (neg2 b5) (neg2 b6) (neg2 b10) b11 (neg2 b1)
  have b35 : ¬ v 35 := u6x0 (d14205 v h) (neg2 b6) (neg2 b5) b68 b67 (neg2 b1)
  have b43 : ¬ v 43 := u6x0 (d14217 v h) (neg2 b5) (neg2 b6) b68 b67 (neg2 b1)
  exact u5x5 h.g38.c4849 b27 b35 b43 (neg2 b199) b59

theorem d14235 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 49 ∨ ¬ v 12 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b12)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b14 : ¬ v 14 := u4x3 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12)
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  exact u5x5 h.g43.c5855 b14 b122 b47 b55 b63

theorem d14236 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 39 ∨ v 13 ∨ v 331 ∨ v 230 ∨ ¬ v 308 ∨ v 189 ∨ v 46 ∨ v 41 ∨ ¬ v 12 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b68 : ¬ v 68 := u4x1 (d13914 v h) b14 b13 b2
  have b252 : ¬ v 252 := u3x1 h.g49.c6824 (neg2 b308) b14
  have b10 : v 10 := u5x1 h.g10.c1090 b3 b66 b14 b68
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b9 : ¬ v 9 := u4x0 h.g0.c23 (neg2 b11) (neg2 b10) (neg2 b12)
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b47 : v 47 := u5x2 h.g43.c5850 b14 b122 (neg2 b216) b230
  have b37 : v 37 := u5x1 h.g39.c5154 b9 b153 b189 b61
  have b45 : v 45 := u5x1 h.g17.c2159 b41 b46 b67 b68
  exact u4x4 h.g7.c640 (neg2 b37) (neg2 b39) (neg2 b45) (neg2 b47)

theorem d14237 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 12 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b12)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b225 : ¬ v 225 := u5x0 (d10718 v h) b4 b41 b3 b2
  have b189 : ¬ v 189 := u5x0 (d10717 v h) b4 b41 b3 b122
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b194 : v 194 := u6x2 (d13951 v h) b230 (neg2 b5) (neg2 b11) b3 (neg2 b1)
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b331 : ¬ v 331 := u3x0 h.g51.c7011 (neg2 b194) b2
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b13 : ¬ v 13 := u6x0 (d14235 v h) (neg2 b49) (neg2 b12) (neg2 b5) (neg2 b57) (neg2 b1)
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b14 : v 14 := u12x0 (d14236 v h) (neg2 b39) b13 b331 b230 (neg2 b308) b189 b46 b41 (neg2 b12) (neg2 b11) (neg2 b1)
  have b38 : ¬ v 38 := u4x2 h.g3.c278 (neg2 b12) (neg2 b14) (neg2 b39)
  have b22 : v 22 := u5x0 h.g42.c5647 b38 b163 b54 b62
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b58 : v 58 := u5x0 h.g21.c2890 b61 b62 b71 b72
  have b50 : v 50 := u5x0 h.g19.c2511 b69 b54 b71 b72
  exact u4x4 h.g9.c757 (neg2 b49) (neg2 b50) (neg2 b57) (neg2 b58)

theorem d14238 (v : Nat → Prop) (h : Inputs v) : v 225 ∨ v 189 ∨ ¬ v 14 ∨ v 13 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : ¬ v 225 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  exact u4x4 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34) (neg2 b39)

theorem d14239 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 189 ∨ ¬ v 49 ∨ ¬ v 14 ∨ ¬ v 4 ∨ v 41 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b39)
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b33 : v 33 := u5x0 (d10437 v h) b41 b34 b3 b2
  have b50 : ¬ v 50 := u4x1 h.g9.c757 (neg2 b49) (neg2 b57) (neg2 b58)
  have b55 : ¬ v 55 := u4x3 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b49)
  exact u5x5 h.g19.c2517 b50 b69 b54 b55 b72

theorem d14240 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ ¬ v 49 ∨ ¬ v 14 ∨ v 13 ∨ ¬ v 12 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b4 : v 4 := u5x0 (d14237 v h) (neg2 b12) (neg2 b5) (neg2 b57) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b12)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b194 : v 194 := u6x2 (d13951 v h) b230 (neg2 b5) (neg2 b11) b3 (neg2 b1)
  have b189 : ¬ v 189 := u4x3 (d7987 v h) b230 b3 b41
  have b225 : v 225 := u6x0 (d14238 v h) b189 (neg2 b14) b13 (neg2 b4) (neg2 b1)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b383 : ¬ v 383 := u3x0 h.g56.c7446 (neg2 b176) b62
  have b355 : ¬ v 355 := u3x0 h.g53.c7214 (neg2 b176) b62
  have b299 : ¬ v 299 := u3x0 h.g48.c6749 (neg2 b176) b62
  have b39 : ¬ v 39 := u8x0 (d14239 v h) b189 (neg2 b49) (neg2 b14) (neg2 b4) b41 (neg2 b57) (neg2 b1)
  have b63 : v 63 := u5x4 h.g42.c5804 b13 b39 b153 b189
  have b58 : ¬ v 58 := u4x2 h.g4.c348 (neg2 b4) (neg2 b14) (neg2 b63)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b22 : v 22 := u5x0 h.g42.c5611 b127 b46 b54 b62
  have b18 : v 18 := u5x0 h.g35.c4452 b127 b163 (neg2 b194) b58
  exact u4x4 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18) (neg2 b22)

theorem d14241 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 230 ∨ ¬ v 49 ∨ ¬ v 14 ∨ v 13 ∨ ¬ v 4 ∨ v 41 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b225 : v 225 := u6x0 (d14238 v h) b189 (neg2 b14) b13 (neg2 b4) (neg2 b1)
  have b39 : ¬ v 39 := u8x0 (d14239 v h) b189 (neg2 b49) (neg2 b14) (neg2 b4) b41 (neg2 b57) (neg2 b1)
  have b194 : v 194 := u5x3 h.g33.c4141 b3 b122 b41 (neg2 b225)
  have b63 : v 63 := u5x4 h.g42.c5804 b13 b39 b153 b189
  have b58 : v 58 := u5x2 (d13651 v h) (neg2 b230) (neg2 b194) b61 b2
  exact u4x4 h.g4.c348 (neg2 b4) (neg2 b14) (neg2 b58) (neg2 b63)

theorem d14242 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 14 ∨ v 13 ∨ ¬ v 12 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : v 4 := u5x0 (d14237 v h) (neg2 b12) (neg2 b5) (neg2 b57) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b12)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b230 : v 230 := u8x0 (d14240 v h) (neg2 b49) (neg2 b14) b13 (neg2 b12) (neg2 b5) (neg2 b57) (neg2 b1)
  have b189 : v 189 := u9x0 (d14241 v h) (neg2 b230) (neg2 b49) (neg2 b14) b13 (neg2 b4) b41 (neg2 b57) (neg2 b1)
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b18 : v 18 := u5x0 h.g12.c1376 b69 b22 (neg2 b75) b72
  have b38 : v 38 := u5x1 h.g42.c5647 b22 b163 b54 b62
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b34 : ¬ v 34 := u4x2 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b38)
  exact u5x5 h.g35.c4437 b2 b34 (neg2 b158) b50 b58

theorem d14243 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 13 ∨ ¬ v 12 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : v 4 := u5x0 (d14237 v h) (neg2 b12) (neg2 b5) (neg2 b57) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b12)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b49 : ¬ v 49 := u7x0 (d14242 v h) (neg2 b14) b13 (neg2 b12) (neg2 b5) (neg2 b57) (neg2 b1)
  have b225 : ¬ v 225 := u4x0 (d7991 v h) b3 b49 b41
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b189 : v 189 := u6x1 (d14238 v h) b225 (neg2 b14) b13 (neg2 b4) (neg2 b1)
  have b50 : v 50 := u4x0 (d9959 v h) (neg2 b230) b49 (neg2 b158)
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b54 : ¬ v 54 := u4x3 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b50)
  have b55 : ¬ v 55 := u4x3 h.g3.c320 (neg2 b4) (neg2 b14) (neg2 b50)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b39 : v 39 := u5x1 h.g43.c5808 b13 b153 b55 b225
  have b38 : v 38 := u5x1 h.g42.c5647 b22 b163 b54 b62
  exact u4x4 h.g3.c278 (neg2 b12) (neg2 b14) (neg2 b38) (neg2 b39)

theorem d14244 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 9 ∨ v 14 ∨ v 13 ∨ ¬ v 4 ∨ v 46 ∨ v 41 ∨ ¬ v 12 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b68 : ¬ v 68 := u4x1 (d13914 v h) b14 b13 b2
  have b10 : v 10 := u5x1 h.g10.c1090 b3 b66 b14 b68
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b332 : ¬ v 332 := u3x0 h.g51.c7019 (neg2 b230) b2
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b216 : ¬ v 216 := u3x1 h.g46.c6551 (neg2 b275) b13
  have b331 : ¬ v 331 := u3x0 h.g51.c7014 (neg2 b208) b9
  have b37 : v 37 := u5x1 h.g40.c5157 b9 b153 (neg2 b208) b61
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b34 : ¬ v 34 := u4x2 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b37)
  have b38 : ¬ v 38 := u4x3 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b37)
  have b47 : v 47 := u5x2 h.g43.c5848 b14 b122 b194 (neg2 b252)
  have b45 : v 45 := u5x1 h.g17.c2159 b41 b46 b67 b68
  have b39 : v 39 := u5x3 h.g15.c1867 b34 b69 b38 b72
  exact u4x4 h.g7.c640 (neg2 b37) (neg2 b39) (neg2 b45) (neg2 b47)

theorem d14245 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 12 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : v 4 := u5x0 (d14237 v h) (neg2 b12) (neg2 b5) (neg2 b57) (neg2 b1)
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b12)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b14 : ¬ v 14 := u6x0 (d14243 v h) b13 (neg2 b12) (neg2 b5) (neg2 b57) (neg2 b1)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b68 : ¬ v 68 := u4x1 (d13914 v h) b14 b13 b2
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b10 : v 10 := u5x1 h.g10.c1090 b3 b66 b14 b68
  have b9 : ¬ v 9 := u4x0 h.g0.c23 (neg2 b11) (neg2 b10) (neg2 b12)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b230 : ¬ v 230 := u9x0 (d14244 v h) b9 b14 b13 (neg2 b4) b46 b41 (neg2 b12) (neg2 b1)
  have b194 : v 194 := u6x2 (d13951 v h) b230 (neg2 b5) (neg2 b11) b3 (neg2 b1)
  have b189 : ¬ v 189 := u4x3 (d7987 v h) b230 b3 b41
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b37 : v 37 := u5x1 h.g39.c5154 b9 b153 b189 b61
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b34 : ¬ v 34 := u4x2 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b37)
  have b38 : ¬ v 38 := u4x3 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b37)
  have b252 : ¬ v 252 := u3x1 h.g46.c6559 (neg2 b276) b13
  have b71 : v 71 := u5x3 h.g15.c1861 b34 b69 b38 b72
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  exact u5x5 h.g51.c7058 (neg2 b71) b333 b334 b335 b336

theorem d14246 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b12)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b13 : v 13 := u5x0 (d14245 v h) (neg2 b12) (neg2 b5) (neg2 b57) (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b14 : ¬ v 14 := u4x3 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12)
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b49 : ¬ v 49 := u6x1 (d14235 v h) (neg2 b13) (neg2 b12) (neg2 b5) (neg2 b57) (neg2 b1)
  have b58 : v 58 := u5x0 h.g21.c2896 b61 b62 b63 b72
  have b64 : v 64 := u5x4 h.g21.c2979 b59 b61 b62 b63
  have b194 : v 194 := u5x3 h.g43.c5849 b14 b122 b47 b63
  have b225 : ¬ v 225 := u4x0 (d7991 v h) b3 b49 b41
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b50 : v 50 := u4x0 (d9959 v h) (neg2 b230) b49 (neg2 b158)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b56 : ¬ v 56 := u4x1 h.g9.c769 (neg2 b50) (neg2 b58) (neg2 b64)
  have b34 : v 34 := u5x1 h.g35.c4433 b2 (neg2 b158) (neg2 b194) (neg2 b230)
  have b40 : v 40 := u5x1 h.g44.c6133 b15 b153 b56 b225
  exact u4x4 h.g8.c685 (neg2 b34) (neg2 b40) (neg2 b58) (neg2 b64)

theorem d14247 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 58 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  exact u5x5 h.g12.c1376 b18 b69 b22 (neg2 b75) b72

theorem d14248 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 59 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b58 : v 58 := u5x0 h.g21.c2896 b61 b62 b63 b72
  have b76 : v 76 := u5x4 h.g21.c2977 b59 b61 b62 b63
  have b17 : ¬ v 17 := u4x0 (d14247 v h) (neg2 b58) (neg2 b57) (neg2 b1)
  have b113 : v 113 := u5x3 (d11743 v h) b17 (neg2 b75) b114 (neg2 b76)
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  exact u5x5 h.g15.c1867 b34 b69 b38 b39 b72

theorem d14249 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 58 ∨ ¬ v 230 ∨ v 14 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u4x0 (d14247 v h) (neg2 b58) (neg2 b57) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b13 : ¬ v 13 := u4x0 (d14248 v h) b59 (neg2 b57) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b68 : ¬ v 68 := u4x1 (d13914 v h) b14 b13 b2
  have b10 : v 10 := u5x1 h.g10.c1090 b3 b66 b14 b68
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b64 : v 64 := u5x4 h.g21.c2979 b59 b61 b62 b63
  have b96 : ¬ v 96 := u5x4 h.g21.c2978 b59 b61 b62 b63
  have b76 : v 76 := u5x4 h.g21.c2977 b59 b61 b62 b63
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b227 : v 227 := u5x2 h.g31.c3954 (neg2 b230) b226 b228 b229
  have b4 : v 4 := u3x2 h.g31.c3932 (neg2 b227) (neg2 b70)
  have b67 : ¬ v 67 := u6x1 (d13744 v h) (neg2 b64) (neg2 b4) (neg2 b58) (neg2 b57) (neg2 b1)
  have b50 : v 50 := u11x2 (d13740 v h) (neg2 b10) (neg2 b4) (neg2 b5) b68 b116 b3 b59 (neg2 b58) (neg2 b57) (neg2 b1)
  exact u8x8 (d13732 v h) (neg2 b50) (neg2 b10) b67 (neg2 b4) b68 (neg2 b58) (neg2 b57) b66

theorem d14250 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 63 ∨ ¬ v 58 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b39 : ¬ v 39 := u4x1 h.g8.c678 (neg2 b33) (neg2 b57) (neg2 b63)
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  exact u5x5 h.g15.c1867 b34 b69 b38 b39 b72

theorem d14251 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 230 ∨ v 41 ∨ v 14 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b13 : ¬ v 13 := u4x0 (d14248 v h) b59 (neg2 b57) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b17 : ¬ v 17 := u4x0 (d14247 v h) (neg2 b58) (neg2 b57) (neg2 b1)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b63 : v 63 := u7x0 (d14249 v h) (neg2 b58) (neg2 b230) b14 (neg2 b5) (neg2 b57) (neg2 b1)
  have b33 : ¬ v 33 := u5x0 (d14250 v h) (neg2 b63) (neg2 b58) (neg2 b57) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b34 : v 34 := u5x2 (d10437 v h) b33 b41 b3 b2
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b39 : ¬ v 39 := u4x1 h.g8.c684 (neg2 b34) (neg2 b58) (neg2 b63)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : ¬ v 84 := u6x0 (d11343 v h) b250 b214 b178 b13 b39
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d14252 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 41 ∨ v 14 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b13 : ¬ v 13 := u4x0 (d14248 v h) b59 (neg2 b57) (neg2 b1)
  have b68 : ¬ v 68 := u4x1 (d13914 v h) b14 b13 b2
  have b10 : v 10 := u5x1 h.g10.c1090 b3 b66 b14 b68
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x0 (d14246 v h) (neg2 b5) (neg2 b57) (neg2 b1)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b58 : ¬ v 58 := u7x0 (d14251 v h) (neg2 b230) b41 b14 (neg2 b5) (neg2 b57) (neg2 b1)
  have b71 : v 71 := u5x3 h.g21.c2890 b58 b61 b62 b72
  have b194 : ¬ v 194 := u5x1 (d13651 v h) (neg2 b230) b58 b61 b2
  have b4 : v 4 := u6x0 (d13389 v h) b3 b12 (neg2 b71) (neg2 b11) (neg2 b1)
  have b189 : ¬ v 189 := u5x0 (d11161 v h) b14 (neg2 b71) b306 b3
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b34 : v 34 := u5x1 h.g35.c4430 b2 (neg2 b158) b189 (neg2 b230)
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b6 : v 6 := u5x0 h.g37.c4714 b122 b43 (neg2 b199) b59
  have b9 : v 9 := u5x0 h.g39.c5154 b37 b153 b189 b61
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d14253 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 14 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b13 : ¬ v 13 := u4x0 (d14248 v h) b59 (neg2 b57) (neg2 b1)
  have b68 : ¬ v 68 := u4x1 (d13914 v h) b14 b13 b2
  have b10 : v 10 := u5x1 h.g10.c1090 b3 b66 b14 b68
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b12 : ¬ v 12 := u4x0 (d14246 v h) (neg2 b5) (neg2 b57) (neg2 b1)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b230 : ¬ v 230 := u6x0 (d14252 v h) b41 b14 (neg2 b5) (neg2 b57) (neg2 b1)
  have b194 : v 194 := u6x1 (d13390 v h) b230 b3 b12 (neg2 b11) (neg2 b1)
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b189 : ¬ v 189 := u4x3 (d7987 v h) b230 b3 b41
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b39 : v 39 := u8x1 (d13188 v h) b189 b180 b13 b14 b306 b3 (neg2 b70)
  have b46 : v 46 := u5x2 h.g41.c5530 b12 b122 b54 b62
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  have b6 : v 6 := u5x0 h.g37.c4714 b122 b43 (neg2 b199) b59
  have b225 : ¬ v 225 := u4x2 (d8512 v h) b41 b43 (neg2 b199)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b34 : v 34 := u5x1 h.g35.c4432 b2 (neg2 b158) (neg2 b194) b225
  have b37 : v 37 := u5x1 h.g39.c5154 b9 b153 b189 b61
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b4 : ¬ v 4 := u4x0 h.g3.c262 (neg2 b10) (neg2 b34) (neg2 b37)
  have b27 : v 27 := u5x0 h.g38.c4849 b35 b43 (neg2 b199) b59
  have b71 : ¬ v 71 := u6x3 (d13389 v h) b4 b3 b12 (neg2 b11) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b26 : v 26 := u7x3 (d12376 v h) b71 b2 b72 (neg2 b27) (neg2 b5) b69
  have b31 : v 31 := u5x3 h.g13.c1578 b25 b29 b66 b68
  exact u4x4 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34) (neg2 b39)

theorem d14254 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b13 : ¬ v 13 := u4x0 (d14248 v h) b59 (neg2 b57) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x0 (d14246 v h) (neg2 b5) (neg2 b57) (neg2 b1)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b68 : ¬ v 68 := u4x1 (d13914 v h) b14 b13 b2
  have b10 : v 10 := u5x1 h.g10.c1090 b3 b66 b14 b68
  have b41 : v 41 := u5x0 (d14253 v h) b14 (neg2 b5) (neg2 b57) (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b194 : v 194 := u5x3 h.g41.c5524 b12 b122 b46 b62
  have b212 : ¬ v 212 := u5x3 h.g41.c5527 b12 b122 b46 b62
  have b6 : v 6 := u5x0 h.g37.c4714 b122 b43 (neg2 b199) b59
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b331 : ¬ v 331 := u3x0 h.g51.c7011 (neg2 b194) b2
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b252 : ¬ v 252 := u3x1 h.g49.c6824 (neg2 b308) b14
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b34 : v 34 := u5x1 h.g35.c4432 b2 (neg2 b158) (neg2 b194) b225
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b39 : v 39 := u5x1 h.g43.c5805 b13 b153 (neg2 b216) b225
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b19 : v 19 := u3x2 h.g51.c7078 (neg2 b339) (neg2 b199)
  have b18 : v 18 := u3x2 h.g51.c7077 (neg2 b339) (neg2 b194)
  have b47 : v 47 := u5x2 h.g43.c5850 b14 b122 (neg2 b216) b230
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  have b33 : v 33 := u7x1 (d8403 v h) b68 b66 (neg2 b34) (neg2 b18) b17 b67
  exact u4x4 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41) (neg2 b47)

theorem d14255 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 34 ∨ v 230 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b12 : ¬ v 12 := u4x0 (d14246 v h) (neg2 b5) (neg2 b57) (neg2 b1)
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b194 : v 194 := u6x1 (d13390 v h) b230 b3 b12 (neg2 b11) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b4 : ¬ v 4 := u9x7 (d13668 v h) (neg2 b41) b59 (neg2 b5) b230 (neg2 b34) (neg2 b194) (neg2 b11) (neg2 b1)
  have b71 : ¬ v 71 := u6x3 (d13389 v h) b4 b3 b12 (neg2 b11) (neg2 b1)
  have b58 : v 58 := u5x0 h.g21.c2890 b61 b62 b71 b72
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  exact u4x4 h.g8.c729 (neg2 b41) (neg2 b42) (neg2 b57) (neg2 b58)

theorem d14256 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 230 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b14 : v 14 := u4x0 (d14254 v h) (neg2 b5) (neg2 b57) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b13 : ¬ v 13 := u4x0 (d14248 v h) b59 (neg2 b57) (neg2 b1)
  have b12 : ¬ v 12 := u4x0 (d14246 v h) (neg2 b5) (neg2 b57) (neg2 b1)
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b189 : ¬ v 189 := u4x3 (d7987 v h) b230 b3 b41
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : v 46 := u5x2 h.g41.c5530 b12 b122 b54 b62
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  have b225 : ¬ v 225 := u4x2 (d8512 v h) b41 b43 (neg2 b199)
  have b4 : ¬ v 4 := u6x4 (d14238 v h) b225 b189 (neg2 b14) b13 (neg2 b1)
  have b71 : ¬ v 71 := u6x3 (d13389 v h) b4 b3 b12 (neg2 b11) (neg2 b1)
  have b58 : v 58 := u5x0 h.g21.c2890 b61 b62 b71 b72
  have b50 : v 50 := u5x0 h.g19.c2511 b69 b54 b71 b72
  exact u4x4 h.g9.c757 (neg2 b49) (neg2 b50) (neg2 b57) (neg2 b58)

theorem d14257 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b12 : ¬ v 12 := u4x0 (d14246 v h) (neg2 b5) (neg2 b57) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b194 : v 194 := u6x1 (d13390 v h) b230 b3 b12 (neg2 b11) (neg2 b1)
  have b41 : v 41 := u5x0 (d14256 v h) b230 (neg2 b5) (neg2 b57) (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b34 : ¬ v 34 := u6x1 (d14255 v h) (neg2 b41) b230 (neg2 b5) (neg2 b57) (neg2 b1)
  have b6 : v 6 := u5x0 h.g37.c4714 b122 b43 (neg2 b199) b59
  have b225 : v 225 := u5x4 h.g35.c4432 b2 b34 (neg2 b158) (neg2 b194)
  have b308 : v 308 := u7x1 (d13176 v h) (neg2 b5) b46 b230 (neg2 b6) (neg2 b11) (neg2 b1)
  exact u3x3 h.g48.c6819 (neg2 b308) (neg2 b225) b3

theorem d14258 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 230 ∨ v 317 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b189 : v 189 := u5x3 h.g35.c4430 b2 b34 (neg2 b158) (neg2 b230)
  have b33 : v 33 := u7x2 (d10106 v h) (neg2 b230) (neg2 b189) b345 b317 b373 b34
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  exact u9x9 (d10509 v h) (neg2 b230) b346 b374 b290 b82 b345 b373 b289 b34

theorem d14259 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x0 (d14246 v h) (neg2 b5) (neg2 b57) (neg2 b1)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b230 : v 230 := u4x0 (d14257 v h) (neg2 b5) (neg2 b57) (neg2 b1)
  have b34 : v 34 := u5x0 (d14258 v h) (neg2 b230) b317 (neg2 b5) (neg2 b1)
  have b14 : v 14 := u4x0 (d14254 v h) (neg2 b5) (neg2 b57) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b13 : ¬ v 13 := u4x0 (d14248 v h) b59 (neg2 b57) (neg2 b1)
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b55 : v 55 := u5x3 h.g43.c5808 b13 b39 b153 b225
  have b50 : ¬ v 50 := u4x2 h.g3.c320 (neg2 b4) (neg2 b14) (neg2 b55)
  have b49 : v 49 := u4x2 (d9959 v h) b50 (neg2 b230) (neg2 b158)
  have b63 : ¬ v 63 := u4x3 h.g9.c762 (neg2 b49) (neg2 b55) (neg2 b57)
  have b58 : v 58 := u5x0 h.g21.c2896 b61 b62 b63 b72
  have b64 : v 64 := u5x4 h.g21.c2979 b59 b61 b62 b63
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b40 : ¬ v 40 := u4x1 h.g8.c685 (neg2 b34) (neg2 b58) (neg2 b64)
  have b56 : ¬ v 56 := u4x1 h.g9.c763 (neg2 b49) (neg2 b57) (neg2 b64)
  exact u5x5 h.g44.c6133 b15 b40 b153 b56 b225

theorem d14260 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b12 : ¬ v 12 := u4x0 (d14246 v h) (neg2 b5) (neg2 b57) (neg2 b1)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b13 : ¬ v 13 := u4x0 (d14248 v h) b59 (neg2 b57) (neg2 b1)
  have b14 : v 14 := u4x0 (d14254 v h) (neg2 b5) (neg2 b57) (neg2 b1)
  have b230 : v 230 := u4x0 (d14257 v h) (neg2 b5) (neg2 b57) (neg2 b1)
  have b34 : v 34 := u5x0 (d14258 v h) (neg2 b230) b317 (neg2 b5) (neg2 b1)
  have b308 : ¬ v 308 := u4x0 (d14259 v h) (neg2 b5) (neg2 b57) (neg2 b1)
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b46 : v 46 := u5x2 h.g41.c5527 b12 b122 (neg2 b212) b62
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  have b225 : ¬ v 225 := u4x2 (d8512 v h) b41 b43 (neg2 b199)
  have b4 : ¬ v 4 := u6x4 (d14238 v h) b225 b189 (neg2 b14) b13 (neg2 b1)
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b71 : ¬ v 71 := u6x3 (d13389 v h) b4 b3 b12 (neg2 b11) (neg2 b1)
  have b58 : v 58 := u5x0 h.g21.c2890 b61 b62 b71 b72
  have b17 : ¬ v 17 := u4x0 (d14247 v h) (neg2 b58) (neg2 b57) (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b58)
  have b33 : ¬ v 33 := u4x0 h.g8.c673 (neg2 b34) (neg2 b57) (neg2 b58)
  have b76 : v 76 := u5x4 h.g21.c2977 b59 b61 b62 b63
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : v 113 := u5x3 (d11743 v h) b17 (neg2 b75) b114 (neg2 b76)
  exact u2x2 h.g23.c3193 (neg2 b113) b81

theorem d14261 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 59 ∨ ¬ v 34 ∨ ¬ v 230 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b332 : ¬ v 332 := u3x0 h.g51.c7019 (neg2 b230) b2
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b13 : ¬ v 13 := u4x0 (d14248 v h) b59 (neg2 b57) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b68 : ¬ v 68 := u6x0 (d14177 v h) b227 (neg2 b230) b59 b5 (neg2 b1)
  have b18 : v 18 := u5x0 (d13890 v h) b155 b5 b13 (neg2 b1)
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b58 : ¬ v 58 := u7x4 (d13726 v h) (neg2 b34) b68 (neg2 b18) b67 (neg2 b57) b66
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b71 : v 71 := u5x3 h.g21.c2890 b58 b61 b62 b72
  exact u6x6 (d13389 v h) b4 b3 b12 (neg2 b71) (neg2 b11) (neg2 b1)

theorem d14262 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 35 ∨ ¬ v 34 ∨ ¬ v 230 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b332 : ¬ v 332 := u3x0 h.g51.c7019 (neg2 b230) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b13 : ¬ v 13 := u4x0 (d14248 v h) b59 (neg2 b57) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b4 : v 4 := u6x0 (d14261 v h) b59 (neg2 b34) (neg2 b230) (neg2 b57) (neg2 b1)
  have b6 : ¬ v 6 := u4x1 h.g3.c260 (neg2 b4) (neg2 b34) (neg2 b35)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b68 : ¬ v 68 := u5x0 (d14144 v h) b5 b13 b6 (neg2 b1)
  have b58 : v 58 := u5x0 h.g21.c2890 b61 b62 b71 b72
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b33 : ¬ v 33 := u4x0 h.g8.c673 (neg2 b34) (neg2 b57) (neg2 b58)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  exact u5x5 h.g15.c1816 b33 b37 b66 b67 b68

theorem d14263 (v : Nat → Prop) (h : Inputs v) : v 225 ∨ ¬ v 34 ∨ ¬ v 230 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : ¬ v 225 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b59 : v 59 := u6x0 (d14262 v h) (neg2 b35) (neg2 b34) (neg2 b230) (neg2 b57) (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b59)
  have b63 : v 63 := u5x3 h.g21.c2896 b58 b61 b62 b72
  have b71 : v 71 := u5x3 h.g21.c2890 b58 b61 b62 b72
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b39 : ¬ v 39 := u4x1 h.g8.c689 (neg2 b35) (neg2 b59) (neg2 b63)
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b189 : v 189 := u5x3 h.g42.c5802 b13 b39 b153 b225
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  exact u5x5 (d11161 v h) (neg2 b189) b14 (neg2 b71) b306 b3

theorem d14264 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 225 ∨ ¬ v 9 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b41 : v 41 := u5x2 (d10718 v h) (neg2 b225) b4 b3 b2
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b12 : ¬ v 12 := u7x2 (d13663 v h) (neg2 b9) (neg2 b41) b194 (neg2 b11) b61 (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g41.c5524 b12 b122 b46 b194 b62

theorem d14265 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 4 ∨ ¬ v 225 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b6 : v 6 := u3x2 h.g48.c6813 (neg2 b307) (neg2 b199)
  have b46 : v 46 := u5x2 h.g41.c5527 b12 b122 (neg2 b212) b62
  have b41 : v 41 := u6x3 (d10728 v h) (neg2 b225) (neg2 b6) (neg2 b4) b3 (neg2 b199)
  exact u4x4 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41) (neg2 b46)

theorem d14267 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 230 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b360 : ¬ v 360 := u3x0 h.g53.c7251 (neg2 b230) b2
  have b332 : ¬ v 332 := u3x0 h.g51.c7019 (neg2 b230) b2
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b13 : ¬ v 13 := u8x3 (d13932 v h) (neg2 b12) (neg2 b9) b360 b359 (neg2 b11) b3 b2
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b68 : v 68 := u5x4 h.g10.c1084 b3 b10 b66 b67
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b357 : v 357 := u5x1 h.g53.c7257 (neg2 b68) b358 b359 b360
  have b15 : ¬ v 15 := u4x1 h.g0.c27 (neg2 b11) (neg2 b12) (neg2 b16)
  have b148 : v 148 := u2x1 h.g53.c7225 (neg2 b357)
  exact u2x2 (d8053 v h) (neg2 b148) b15

theorem d14268 (v : Nat → Prop) (h : Inputs v) : v 225 ∨ ¬ v 230 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : ¬ v 225 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x0 (d14267 v h) (neg2 b230) (neg2 b57) (neg2 b1)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b34 : ¬ v 34 := u5x1 (d14263 v h) b225 (neg2 b230) (neg2 b57) (neg2 b1)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b189 : v 189 := u5x3 h.g35.c4430 b2 b34 (neg2 b158) (neg2 b230)
  have b33 : v 33 := u7x2 (d10106 v h) (neg2 b230) (neg2 b189) b345 b317 b373 b34
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b71 : v 71 := u5x3 h.g15.c1861 b34 b69 b38 b72
  have b39 : v 39 := u5x3 h.g15.c1867 b34 b69 b38 b72
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b14 : v 14 := u5x1 (d11161 v h) (neg2 b189) (neg2 b71) b306 b3
  exact u4x4 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35) (neg2 b39)

theorem d14269 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b12 : ¬ v 12 := u4x0 (d14267 v h) (neg2 b230) (neg2 b57) (neg2 b1)
  have b225 : v 225 := u4x0 (d14268 v h) (neg2 b230) (neg2 b57) (neg2 b1)
  have b4 : v 4 := u5x0 (d14264 v h) (neg2 b225) (neg2 b9) (neg2 b57) (neg2 b1)
  exact u5x5 (d14265 v h) b12 (neg2 b4) (neg2 b225) (neg2 b57) (neg2 b1)

theorem d14270 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 9 ∨ ¬ v 225 ∨ ¬ v 4 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b12 : v 12 := u5x0 (d14265 v h) (neg2 b4) (neg2 b225) (neg2 b57) (neg2 b1)
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b41 : v 41 := u6x3 (d10728 v h) (neg2 b225) (neg2 b6) (neg2 b4) b3 (neg2 b199)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b53 : v 53 := u5x3 h.g40.c5205 b10 b122 b45 b61
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b53)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b50 : v 50 := u4x0 (d10029 v h) (neg2 b225) b49 b2
  have b22 : v 22 := u5x0 h.g42.c5611 b127 b46 b54 b62
  have b51 : ¬ v 51 := u4x3 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50)
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  have b163 : ¬ v 163 := u9x0 (d9000 v h) b379 b351 b323 b89 b381 b325 b353 b51
  exact u5x5 h.g33.c4210 b17 b127 b163 b49 (neg2 b225)

theorem d14271 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 225 ∨ ¬ v 4 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b12 : v 12 := u5x0 (d14265 v h) (neg2 b4) (neg2 b225) (neg2 b57) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b6 : ¬ v 6 := u6x0 (d14270 v h) (neg2 b9) (neg2 b225) (neg2 b4) (neg2 b57) (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b58 : v 58 := u5x0 h.g21.c2890 b61 b62 b71 b72
  have b68 : v 68 := u5x4 h.g10.c1084 b3 b10 b66 b67
  have b198 : ¬ v 198 := u8x0 (d10703 v h) (neg2 b12) b6 b67 (neg2 b9) b5 b3 b2
  have b17 : ¬ v 17 := u4x0 (d14247 v h) (neg2 b58) (neg2 b57) (neg2 b1)
  have b13 : v 13 := u5x2 (d14144 v h) (neg2 b68) b5 b6 (neg2 b1)
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b49 : v 49 := u5x3 h.g33.c4210 b17 b127 b163 (neg2 b225)
  have b59 : v 59 := u4x1 (d14248 v h) (neg2 b13) (neg2 b57) (neg2 b1)
  exact u4x4 h.g9.c758 (neg2 b49) (neg2 b51) (neg2 b57) (neg2 b59)

theorem d14272 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 225 ∨ ¬ v 4 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b9 : ¬ v 9 := u5x0 (d14271 v h) (neg2 b225) (neg2 b4) (neg2 b57) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b12 : v 12 := u5x0 (d14265 v h) (neg2 b4) (neg2 b225) (neg2 b57) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b58 : v 58 := u5x0 h.g21.c2890 b61 b62 b71 b72
  have b17 : ¬ v 17 := u4x0 (d14247 v h) (neg2 b58) (neg2 b57) (neg2 b1)
  have b18 : v 18 := u7x5 (d7601 v h) b235 b163 b17 b127 (neg2 b58) (neg2 b57)
  have b49 : v 49 := u5x3 h.g33.c4210 b17 b127 b163 (neg2 b225)
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  exact u5x5 h.g42.c5593 b22 b127 b163 b54 b62

theorem d14273 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 17 ∨ ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 225 ∨ ¬ v 4 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b19 : ¬ v 19 := u4x2 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b22)
  have b18 : ¬ v 18 := u4x2 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b22)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  exact u8x8 (d10705 v h) b18 b311 b367 b339 (neg2 b225) b17 b5 (neg2 b158)

theorem d14274 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 12 ∨ ¬ v 225 ∨ ¬ v 4 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b50 : ¬ v 50 := u4x2 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b54)
  exact u4x4 (d10029 v h) b50 (neg2 b225) b49 b2

theorem d14275 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 4 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b12 : v 12 := u5x0 (d14265 v h) (neg2 b4) (neg2 b225) (neg2 b57) (neg2 b1)
  have b6 : v 6 := u5x0 (d14272 v h) (neg2 b225) (neg2 b4) (neg2 b57) (neg2 b1)
  have b41 : v 41 := u6x3 (d10728 v h) (neg2 b225) (neg2 b6) (neg2 b4) b3 (neg2 b199)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b54 : ¬ v 54 := u6x0 (d14274 v h) (neg2 b12) (neg2 b225) (neg2 b4) (neg2 b11) (neg2 b1)
  have b22 : v 22 := u5x0 h.g42.c5611 b127 b46 b54 b62
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  exact u8x8 (d14273 v h) (neg2 b22) b17 (neg2 b6) (neg2 b12) (neg2 b225) (neg2 b4) b5 (neg2 b1)

theorem d14276 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 12 ∨ ¬ v 4 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b225 : ¬ v 225 := u4x0 (d14275 v h) (neg2 b4) (neg2 b57) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b230 : ¬ v 230 := u3x0 (d14269 v h) (neg2 b57) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  have b18 : ¬ v 18 := u4x2 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b22)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b13 : ¬ v 13 := u6x1 (d13958 v h) b230 b194 (neg2 b11) b3 (neg2 b1)
  have b6 : ¬ v 6 := u4x1 h.g3.c260 (neg2 b4) (neg2 b34) (neg2 b35)
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b14 : ¬ v 14 := u6x2 (d14238 v h) b225 b189 b13 (neg2 b4) (neg2 b1)
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b47 : ¬ v 47 := u4x3 h.g7.c633 (neg2 b35) (neg2 b39) (neg2 b43)
  exact u5x5 h.g43.c5847 b14 b122 b47 b194 b230

theorem d14277 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 12 ∨ ¬ v 4 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : ¬ v 22 := u5x0 (d14276 v h) (neg2 b12) (neg2 b4) (neg2 b57) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b46 : v 46 := u5x2 h.g42.c5611 b22 b127 b54 b62
  have b163 : v 163 := u5x2 h.g42.c5593 b22 b127 b54 b62
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b42 : ¬ v 42 := u4x2 h.g3.c291 (neg2 b4) (neg2 b12) (neg2 b46)
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b34 : v 34 := u5x1 (d10288 v h) b42 b41 b3 b2
  exact u8x8 (d10738 v h) (neg2 b6) (neg2 b4) b5 b41 (neg2 b34) b153 b3 (neg2 b199)

theorem d14278 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 4 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b225 : ¬ v 225 := u4x0 (d14275 v h) (neg2 b4) (neg2 b57) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b230 : ¬ v 230 := u3x0 (d14269 v h) (neg2 b57) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b54 : v 54 := u5x0 (d14277 v h) (neg2 b12) (neg2 b4) (neg2 b57) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b50 : ¬ v 50 := u4x2 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b54)
  have b41 : v 41 := u4x3 (d7990 v h) b230 b3 b49
  have b34 : v 34 := u5x1 h.g35.c4435 b2 (neg2 b158) b50 b225
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b6 : ¬ v 6 := u4x1 h.g3.c260 (neg2 b4) (neg2 b34) (neg2 b35)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  exact u4x4 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42) (neg2 b43)

theorem d14279 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b230 : ¬ v 230 := u3x0 (d14269 v h) (neg2 b57) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b225 : ¬ v 225 := u4x0 (d14275 v h) (neg2 b4) (neg2 b57) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b12 : ¬ v 12 := u4x0 (d14278 v h) (neg2 b4) (neg2 b57) (neg2 b1)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b194 : v 194 := u6x1 (d13390 v h) b230 b3 b12 (neg2 b11) (neg2 b1)
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b34 : v 34 := u5x1 h.g35.c4432 b2 (neg2 b158) (neg2 b194) b225
  have b6 : ¬ v 6 := u4x1 h.g3.c260 (neg2 b4) (neg2 b34) (neg2 b35)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b235 : ¬ v 235 := u5x4 (d9801 v h) b6 b306 b3 (neg2 b199)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b18 : v 18 := u5x0 h.g35.c4450 b127 b163 (neg2 b194) b235
  have b58 : v 58 := u5x0 h.g21.c2890 b61 b62 b71 b72
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b68 : v 68 := u7x0 (d13561 v h) b3 (neg2 b4) b67 (neg2 b18) (neg2 b58) b66
  have b198 : v 198 := u7x2 (d11410 v h) b6 (neg2 b70) b19 b195 (neg2 b199) b105
  exact u3x3 h.g29.c3748 (neg2 b198) (neg2 b68) b5

theorem d14280 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u3x0 (d14279 v h) (neg2 b57) (neg2 b1)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b230 : ¬ v 230 := u3x0 (d14269 v h) (neg2 b57) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b194 : v 194 := u6x1 (d13390 v h) b230 b3 b12 (neg2 b11) (neg2 b1)
  have b71 : ¬ v 71 := u6x3 (d13389 v h) b4 b3 b12 (neg2 b11) (neg2 b1)
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  have b58 : v 58 := u5x0 h.g21.c2890 b61 b62 b71 b72
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b17 : ¬ v 17 := u4x0 (d14247 v h) (neg2 b58) (neg2 b57) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b34 : v 34 := u5x1 h.g35.c4432 b2 (neg2 b158) (neg2 b194) b225
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b59 : ¬ v 59 := u4x3 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58)
  have b33 : ¬ v 33 := u4x0 h.g8.c673 (neg2 b34) (neg2 b57) (neg2 b58)
  have b13 : ¬ v 13 := u4x0 (d14248 v h) b59 (neg2 b57) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b18 : v 18 := u5x0 (d13890 v h) b155 b5 b13 (neg2 b1)
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b74 : v 74 := u4x1 (d7877 v h) b76 b13 b5
  have b63 : v 63 := u5x3 h.g21.c2977 b59 b61 b62 b76
  have b39 : ¬ v 39 := u4x1 h.g8.c684 (neg2 b34) (neg2 b58) (neg2 b63)
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b37 : v 37 := u5x1 h.g15.c1823 b33 b66 b39 (neg2 b84)
  have b68 : ¬ v 68 := u4x0 (d13174 v h) b23 b13 (neg2 b74)
  have b21 : v 21 := u5x1 h.g12.c1343 b17 (neg2 b74) b23 b68
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d14281 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 35 ∨ ¬ v 34 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u3x0 (d14279 v h) (neg2 b57) (neg2 b1)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b17 : ¬ v 17 := u4x0 (d14247 v h) (neg2 b58) (neg2 b57) (neg2 b1)
  have b33 : ¬ v 33 := u4x0 h.g8.c673 (neg2 b34) (neg2 b57) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b13 : ¬ v 13 := u4x0 (d14248 v h) b59 (neg2 b57) (neg2 b1)
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b18 : v 18 := u5x0 (d13890 v h) b155 b5 b13 (neg2 b1)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b74 : v 74 := u4x1 (d7877 v h) b76 b13 b5
  have b63 : v 63 := u5x3 h.g21.c2977 b59 b61 b62 b76
  have b39 : ¬ v 39 := u4x1 h.g8.c684 (neg2 b34) (neg2 b58) (neg2 b63)
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b37 : v 37 := u5x1 h.g15.c1823 b33 b66 b39 (neg2 b84)
  have b68 : ¬ v 68 := u4x0 (d13174 v h) b23 b13 (neg2 b74)
  have b21 : v 21 := u5x1 h.g12.c1343 b17 (neg2 b74) b23 b68
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d14282 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b12 : v 12 := u3x0 (d14280 v h) (neg2 b57) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u3x0 (d14279 v h) (neg2 b57) (neg2 b1)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b71 : v 71 := u5x3 h.g21.c2890 b58 b61 b62 b72
  have b95 : ¬ v 95 := u5x3 h.g21.c2893 b58 b61 b62 b72
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b9 : ¬ v 9 := u4x0 h.g0.c23 (neg2 b11) (neg2 b10) (neg2 b12)
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d14283 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b58 : v 58 := u3x0 (d14282 v h) (neg2 b57) (neg2 b1)
  have b17 : ¬ v 17 := u4x0 (d14247 v h) (neg2 b58) (neg2 b57) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b4 : ¬ v 4 := u3x0 (d14279 v h) (neg2 b57) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b33 : ¬ v 33 := u4x0 h.g8.c673 (neg2 b34) (neg2 b57) (neg2 b58)
  have b35 : ¬ v 35 := u5x1 (d14281 v h) (neg2 b58) (neg2 b34) (neg2 b57) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b59 : v 59 := u5x4 h.g36.c4669 b5 b35 b153 (neg2 b199)
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b41 : v 41 := u5x2 (d10718 v h) (neg2 b225) b4 b3 b2
  have b163 : ¬ v 163 := u7x6 (d10157 v h) b35 b33 b318 b346 b374 (neg2 b225)
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b49 : v 49 := u5x3 h.g33.c4210 b17 b127 b163 (neg2 b225)
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b50 : ¬ v 50 := u4x1 h.g9.c757 (neg2 b49) (neg2 b57) (neg2 b58)
  have b55 : ¬ v 55 := u4x3 h.g8.c706 (neg2 b41) (neg2 b47) (neg2 b49)
  exact u5x5 h.g19.c2517 b50 b69 b54 b55 b72

theorem d14284 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : ¬ v 34 := u3x0 (d14283 v h) (neg2 b57) (neg2 b1)
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b58 : v 58 := u3x0 (d14282 v h) (neg2 b57) (neg2 b1)
  have b4 : ¬ v 4 := u3x0 (d14279 v h) (neg2 b57) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b41 : v 41 := u5x2 (d10718 v h) (neg2 b225) b4 b3 b2
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b42 : ¬ v 42 := u4x1 h.g8.c729 (neg2 b41) (neg2 b57) (neg2 b58)
  have b39 : v 39 := u5x3 h.g15.c1867 b34 b69 b38 b72
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  exact u4x4 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41) (neg2 b47)

theorem d14285 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b35 : v 35 := u3x0 (d14284 v h) (neg2 b57) (neg2 b1)
  have b58 : v 58 := u3x0 (d14282 v h) (neg2 b57) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b4 : ¬ v 4 := u3x0 (d14279 v h) (neg2 b57) (neg2 b1)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b9 : ¬ v 9 := u5x2 (d14264 v h) b4 (neg2 b225) (neg2 b57) (neg2 b1)
  have b41 : v 41 := u5x2 (d10718 v h) (neg2 b225) b4 b3 b2
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b42 : ¬ v 42 := u4x1 h.g8.c729 (neg2 b41) (neg2 b57) (neg2 b58)
  have b6 : v 6 := u3x2 h.g48.c6813 (neg2 b307) (neg2 b199)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b71 : v 71 := u5x3 h.g17.c2186 b42 b69 b46 b72
  have b37 : v 37 := u5x1 h.g39.c5154 b9 b153 b189 b61
  have b10 : v 10 := u5x0 (d13976 v h) b9 (neg2 b71) b3 b2
  exact u4x4 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35) (neg2 b37)

theorem d14286 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b11 : v 11 := u3x0 (d14234 v h) (neg2 b57) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d14260 v h) (neg2 b57) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b230 : ¬ v 230 := u3x0 (d14269 v h) (neg2 b57) (neg2 b1)
  have b4 : ¬ v 4 := u3x0 (d14279 v h) (neg2 b57) (neg2 b1)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b12 : v 12 := u3x0 (d14280 v h) (neg2 b57) (neg2 b1)
  have b58 : v 58 := u3x0 (d14282 v h) (neg2 b57) (neg2 b1)
  have b34 : ¬ v 34 := u3x0 (d14283 v h) (neg2 b57) (neg2 b1)
  have b225 : ¬ v 225 := u3x0 (d14285 v h) (neg2 b57) (neg2 b1)
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b13 : ¬ v 13 := u6x1 (d13958 v h) b230 b194 (neg2 b11) b3 (neg2 b1)
  have b41 : v 41 := u5x2 h.g33.c4140 b3 b122 b194 b230
  have b9 : ¬ v 9 := u7x0 (d13663 v h) (neg2 b41) (neg2 b12) b194 (neg2 b11) b61 (neg2 b1)
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b42 : ¬ v 42 := u4x1 h.g8.c729 (neg2 b41) (neg2 b57) (neg2 b58)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b71 : v 71 := u5x3 h.g17.c2186 b42 b69 b46 b72
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b336 : v 336 := u5x4 h.g51.c7058 (neg2 b71) b333 b334 b335
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b252 : v 252 := u2x1 h.g51.c7050 (neg2 b336)
  exact u3x3 h.g46.c6559 (neg2 b276) (neg2 b252) b13

theorem d14287 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 41 ∨ v 46 ∨ v 225 ∨ ¬ v 11 ∨ v 4 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b71 : v 71 := u5x3 h.g17.c2186 b42 b69 b46 b72
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b63 : v 63 := u5x3 h.g20.c2797 b57 b61 b66 b68
  have b95 : ¬ v 95 := u5x3 h.g20.c2794 b57 b61 b66 b68
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b189 : ¬ v 189 := u8x0 (d13189 v h) (neg2 b88) b246 b306 b3 b57 (neg2 b11) (neg2 b1)
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  exact u4x4 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b58) (neg2 b63)

theorem d14289 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 41 ∨ v 225 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g1.c114 (neg2 b1) (neg2 b41) (neg2 b43)
  have b35 : ¬ v 35 := u4x1 h.g7.c624 (neg2 b34) (neg2 b42) (neg2 b43)
  exact u5x5 h.g36.c4667 b5 b35 b153 (neg2 b199) b225

theorem d14290 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 34 ∨ v 189 ∨ ¬ v 42 ∨ ¬ v 41 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g1.c116 (neg2 b1) (neg2 b41) (neg2 b45)
  have b37 : ¬ v 37 := u4x1 h.g7.c626 (neg2 b34) (neg2 b42) (neg2 b45)
  exact u5x5 h.g39.c5154 b9 b37 b153 b189 b61

theorem d14291 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 189 ∨ ¬ v 42 ∨ ¬ v 41 ∨ v 225 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b15 : ¬ v 15 := u4x1 h.g1.c119 (neg2 b1) (neg2 b41) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g7.c629 (neg2 b34) (neg2 b42) (neg2 b48)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d14292 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 42 ∨ ¬ v 41 ∨ v 46 ∨ v 225 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b43 : ¬ v 43 := u6x0 (d14289 v h) (neg2 b34) (neg2 b42) (neg2 b41) b225 (neg2 b1)
  have b45 : ¬ v 45 := u6x0 (d14290 v h) (neg2 b34) b189 (neg2 b42) (neg2 b41) (neg2 b1)
  have b48 : ¬ v 48 := u6x0 (d14291 v h) b189 (neg2 b42) (neg2 b41) b225 (neg2 b1)
  have b47 : v 47 := u5x3 h.g18.c2329 b43 b45 b46 b48
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  have b39 : ¬ v 39 := u4x1 h.g7.c628 (neg2 b34) (neg2 b42) (neg2 b47)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d14294 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ ¬ v 189 ∨ ¬ v 11 ∨ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b95 : ¬ v 95 := u5x3 h.g20.c2794 b57 b61 b66 b68
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  exact u8x8 (d13189 v h) (neg2 b189) (neg2 b88) b246 b306 b3 b57 (neg2 b11) (neg2 b1)

theorem d14295 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 46 ∨ ¬ v 11 ∨ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b156 : v 156 := u5x0 (d14294 v h) (neg2 b189) (neg2 b11) b4 (neg2 b1)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b246 : ¬ v 246 := u3x0 h.g32.c4060 (neg2 b87) b46
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b247 : v 247 := u4x3 h.g32.c4070 (neg2 b248) b245 b246
  exact u2x2 h.g32.c4062 (neg2 b247) b96

theorem d14296 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 46 ∨ v 225 ∨ ¬ v 11 ∨ v 4 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b189 : ¬ v 189 := u5x0 (d14295 v h) b46 (neg2 b11) b4 (neg2 b1)
  have b42 : v 42 := u8x0 (d14287 v h) (neg2 b41) b46 b225 (neg2 b11) b4 (neg2 b58) (neg2 b1)
  exact u6x6 (d14292 v h) b189 (neg2 b42) (neg2 b41) b46 b225 (neg2 b1)

theorem d14297 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 248 ∨ v 46 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b246 : ¬ v 246 := u3x0 h.g32.c4060 (neg2 b87) b46
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b247 : v 247 := u4x3 h.g32.c4070 (neg2 b248) b245 b246
  exact u2x2 h.g32.c4062 (neg2 b247) b96

theorem d14298 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 225 ∨ ¬ v 11 ∨ v 4 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b41 : ¬ v 41 := u7x0 (d14296 v h) b46 b225 (neg2 b11) b4 (neg2 b58) (neg2 b1)
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b156 : ¬ v 156 := u4x0 (d14297 v h) (neg2 b248) b46 (neg2 b1)
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b95 : ¬ v 95 := u5x3 h.g20.c2794 b57 b61 b66 b68
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d14299 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 248 ∨ v 54 ∨ ¬ v 194 ∨ v 191 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b67 : v 67 := u5x3 h.g20.c2791 b57 b61 b66 b68
  have b95 : ¬ v 95 := u5x3 h.g20.c2794 b57 b61 b66 b68
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b193 : v 193 := u5x4 h.g28.c3722 (neg2 b194) b190 b191 b192
  have b247 : v 247 := u4x3 h.g32.c4070 (neg2 b248) b245 b246
  have b92 : v 92 := u2x1 h.g28.c3714 (neg2 b193)
  exact u3x3 h.g32.c4069 (neg2 b247) (neg2 b92) b54

theorem d14300 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 11 ∨ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b68 : v 68 := u6x0 (d14299 v h) (neg2 b248) b54 (neg2 b194) b191 (neg2 b1)
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b192 : v 192 := u5x3 h.g28.c3722 (neg2 b194) b190 b191 b193
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b91 : v 91 := u2x1 h.g28.c3706 (neg2 b192)
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b246 : ¬ v 246 := u3x0 h.g32.c4061 (neg2 b91) b54
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d14301 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 225 ∨ v 46 ∨ ¬ v 41 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b42 : v 42 := u5x0 h.g17.c2189 b69 b46 (neg2 b87) b72
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b17 : ¬ v 17 := u4x0 h.g5.c421 (neg2 b18) (neg2 b41) (neg2 b42)
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  exact u5x5 h.g31.c3921 (neg2 b225) b221 b222 b223 b224

theorem d14304 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 47 ∨ ¬ v 88 ∨ ¬ v 67 ∨ ¬ v 6 ∨ v 46 ∨ ¬ v 41 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b43 : v 43 := u5x0 h.g18.c2328 b45 b46 b47 (neg2 b88)
  have b44 : v 44 := u5x0 h.g19.c2409 b45 b46 b47 (neg2 b88)
  have b5 : ¬ v 5 := u4x1 h.g1.c114 (neg2 b1) (neg2 b41) (neg2 b43)
  have b7 : ¬ v 7 := u4x1 h.g1.c115 (neg2 b1) (neg2 b41) (neg2 b44)
  have b8 : ¬ v 8 := u4x1 h.g3.c294 (neg2 b6) (neg2 b43) (neg2 b44)
  have b110 : v 110 := u4x1 (d10343 v h) (neg2 b67) b7 b5
  exact u3x3 h.g22.c3170 (neg2 b110) (neg2 b70) b8

theorem d14305 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 116 ∨ ¬ v 88 ∨ ¬ v 63 ∨ ¬ v 67 ∨ ¬ v 6 ∨ v 194 ∨ v 189 ∨ ¬ v 41 ∨ ¬ v 11 ∨ v 155 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b47 : ¬ v 47 := u4x1 h.g8.c740 (neg2 b42) (neg2 b58) (neg2 b63)
  have b45 : v 45 := u8x0 (d14304 v h) b47 (neg2 b88) (neg2 b67) (neg2 b6) b46 (neg2 b41) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g1.c116 (neg2 b1) (neg2 b41) (neg2 b45)
  have b34 : ¬ v 34 := u6x1 (d14290 v h) (neg2 b45) b189 (neg2 b42) (neg2 b41) (neg2 b1)
  have b37 : v 37 := u5x1 h.g39.c5154 b9 b153 b189 b61
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b33 : ¬ v 33 := u4x0 h.g7.c620 (neg2 b37) (neg2 b41) (neg2 b45)
  have b13 : ¬ v 13 := u6x1 (d13958 v h) b230 b194 (neg2 b11) b3 (neg2 b1)
  have b5 : ¬ v 5 := u6x1 (d13951 v h) b230 b194 (neg2 b11) b3 (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b18 : v 18 := u5x0 (d13890 v h) b155 b5 b13 (neg2 b1)
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b17 : ¬ v 17 := u4x0 h.g5.c421 (neg2 b18) (neg2 b41) (neg2 b42)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  exact u3x3 h.g23.c3212 (neg2 b115) (neg2 b75) b17

theorem d14306 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 4 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b41 : v 41 := u4x0 (d14300 v h) (neg2 b11) b4 (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b189 : ¬ v 189 := u5x0 (d14295 v h) b46 (neg2 b11) b4 (neg2 b1)
  have b225 : v 225 := u6x1 (d14298 v h) b46 (neg2 b11) b4 (neg2 b58) (neg2 b1)
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b6 : v 6 := u3x2 h.g48.c6813 (neg2 b307) (neg2 b199)
  have b156 : ¬ v 156 := u5x0 (d14301 v h) (neg2 b225) b46 (neg2 b41) (neg2 b1)
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b67 : v 67 := u5x3 h.g20.c2791 b57 b61 b66 b68
  have b63 : v 63 := u5x3 h.g20.c2797 b57 b61 b66 b68
  have b95 : ¬ v 95 := u5x3 h.g20.c2794 b57 b61 b66 b68
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b42 : ¬ v 42 := u13x0 (d14305 v h) b116 (neg2 b88) (neg2 b63) (neg2 b67) (neg2 b6) b194 b189 (neg2 b41) (neg2 b11) b155 (neg2 b58) (neg2 b1)
  have b71 : v 71 := u5x3 h.g17.c2186 b42 b69 b46 b72
  have b12 : v 12 := u5x4 (d11164 v h) (neg2 b225) b334 (neg2 b71) b3
  have b335 : v 335 := u5x3 h.g51.c7058 (neg2 b71) b333 b334 b336
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b9 : ¬ v 9 := u7x0 (d13663 v h) (neg2 b41) (neg2 b12) b194 (neg2 b11) b61 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 h.g0.c16 (neg2 b11) (neg2 b6) (neg2 b12)
  have b216 : v 216 := u2x1 h.g51.c7042 (neg2 b335)
  have b37 : v 37 := u5x1 h.g39.c5154 b9 b153 b189 b61
  have b14 : v 14 := u3x2 h.g48.c6816 (neg2 b307) (neg2 b216)
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b59 : ¬ v 59 := u4x2 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b63)
  exact u5x5 (d14127 v h) b59 b57 b35 b5 (neg2 b199)

theorem d14307 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x0 (d14306 v h) b4 (neg2 b58) (neg2 b1)
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b68 : ¬ v 68 := u4x0 (d13565 v h) b4 b11 b2
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d14308 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 68 ∨ v 11 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  exact u5x5 (d12533 v h) b11 b210 b174 b246 (neg2 b68)

theorem d14309 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b4 : v 4 := u3x0 (d14307 v h) (neg2 b58) (neg2 b1)
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b16 : ¬ v 16 := u4x1 h.g4.c349 (neg2 b4) (neg2 b58) (neg2 b64)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b10 : v 10 := u5x1 h.g10.c1086 b3 b66 b67 b16
  have b189 : v 189 := u6x0 (d14231 v h) b225 (neg2 b4) (neg2 b12) b11 (neg2 b1)
  have b41 : v 41 := u4x2 (d7989 v h) b3 b57 (neg2 b189)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b22 : v 22 := u4x0 (d14308 v h) (neg2 b68) b11 (neg2 b75)
  have b18 : ¬ v 18 := u4x2 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b22)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b42 : v 42 := u5x0 h.g17.c2192 b69 b46 b47 b72
  have b48 : ¬ v 48 := u4x1 h.g8.c741 (neg2 b42) (neg2 b58) (neg2 b64)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b43 : v 43 := u5x0 h.g18.c2329 b45 b46 b47 b48
  have b5 : ¬ v 5 := u4x1 h.g1.c114 (neg2 b1) (neg2 b41) (neg2 b43)
  have b6 : ¬ v 6 := u4x1 h.g3.c288 (neg2 b4) (neg2 b42) (neg2 b43)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  exact u4x4 (d11618 v h) b6 (neg2 b71) (neg2 b70) b105

theorem d14310 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 9 ∨ v 67 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b4 : v 4 := u3x0 (d14307 v h) (neg2 b58) (neg2 b1)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b16 : ¬ v 16 := u4x1 h.g4.c349 (neg2 b4) (neg2 b58) (neg2 b64)
  have b10 : v 10 := u5x1 h.g10.c1086 b3 b66 b67 b16
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b11 : v 11 := u3x0 (d14309 v h) (neg2 b58) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : v 37 := u5x1 h.g39.c5154 b9 b153 b189 b61
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d14311 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 67 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b4 : v 4 := u3x0 (d14307 v h) (neg2 b58) (neg2 b1)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b16 : ¬ v 16 := u4x1 h.g4.c349 (neg2 b4) (neg2 b58) (neg2 b64)
  have b10 : v 10 := u5x1 h.g10.c1086 b3 b66 b67 b16
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b11 : v 11 := u3x0 (d14309 v h) (neg2 b58) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b9 : ¬ v 9 := u4x0 h.g0.c23 (neg2 b11) (neg2 b10) (neg2 b12)
  have b18 : v 18 := u5x0 (d14310 v h) b9 b67 (neg2 b58) (neg2 b1)
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  have b17 : v 17 := u5x0 h.g12.c1333 b21 b66 (neg2 b75) b24
  have b20 : v 20 := u5x0 h.g13.c1513 b21 b22 (neg2 b75) b24
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b8 : ¬ v 8 := u4x1 h.g2.c205 (neg2 b4) (neg2 b18) (neg2 b20)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b112 : ¬ v 112 := u3x0 h.g22.c3185 (neg2 b68) b7
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b41 : v 41 := u9x3 (d13877 v h) b71 b57 (neg2 b17) b21 (neg2 b18) b69 (neg2 b11) (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  exact u5x5 h.g17.c2186 b42 b69 b46 b71 b72

theorem d14312 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 67 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x0 (d14311 v h) b67 (neg2 b58) (neg2 b1)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b4 : v 4 := u3x0 (d14307 v h) (neg2 b58) (neg2 b1)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b16 : ¬ v 16 := u4x1 h.g4.c349 (neg2 b4) (neg2 b58) (neg2 b64)
  have b10 : v 10 := u5x1 h.g10.c1086 b3 b66 b67 b16
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b11 : v 11 := u3x0 (d14309 v h) (neg2 b58) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  have b17 : v 17 := u5x0 h.g12.c1333 b21 b66 (neg2 b75) b24
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b20 : v 20 := u5x0 h.g13.c1513 b21 b22 (neg2 b75) b24
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b8 : ¬ v 8 := u4x1 h.g2.c205 (neg2 b4) (neg2 b18) (neg2 b20)
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b204 : ¬ v 204 := u3x1 h.g48.c6814 (neg2 b307) b8
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d14313 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b11 : v 11 := u3x0 (d14309 v h) (neg2 b58) (neg2 b1)
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b18 : ¬ v 18 := u4x0 (d14312 v h) b67 (neg2 b58) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b9 : v 9 := u5x1 (d14310 v h) b18 b67 (neg2 b58) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  have b21 : ¬ v 21 := u4x2 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b22)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b24 : v 24 := u5x4 h.g12.c1330 b17 b21 b66 b67
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b15 : ¬ v 15 := u4x1 h.g0.c55 (neg2 b11) (neg2 b22) (neg2 b24)
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  exact u4x4 h.g8.c685 (neg2 b34) (neg2 b40) (neg2 b58) (neg2 b64)

theorem d14314 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b67 : v 67 := u3x0 (d14313 v h) (neg2 b58) (neg2 b1)
  have b11 : v 11 := u3x0 (d14309 v h) (neg2 b58) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b230 : ¬ v 230 := u12x0 (d10009 v h) b283 b367 b339 b365 b337 b281 b282 b338 b366 b74 b18
  exact u6x6 (d13951 v h) b230 (neg2 b5) b194 (neg2 b11) b3 (neg2 b1)

theorem d14315 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 62 ∨ v 12 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  exact u4x4 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41) (neg2 b46)

theorem d14316 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b4 : v 4 := u3x0 (d14307 v h) (neg2 b58) (neg2 b1)
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b59 : v 59 := u7x6 (d9241 v h) (neg2 b163) (neg2 b199) b382 b354 b326 b93
  exact u4x4 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58) (neg2 b59)

theorem d14317 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b163 : ¬ v 163 := u3x0 (d14316 v h) (neg2 b58) (neg2 b1)
  have b18 : v 18 := u3x0 (d14314 v h) (neg2 b58) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b67 : v 67 := u3x0 (d14313 v h) (neg2 b58) (neg2 b1)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b11 : v 11 := u3x0 (d14309 v h) (neg2 b58) (neg2 b1)
  have b4 : v 4 := u3x0 (d14307 v h) (neg2 b58) (neg2 b1)
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  have b12 : ¬ v 12 := u4x1 h.g2.c207 (neg2 b4) (neg2 b18) (neg2 b22)
  have b62 : ¬ v 62 := u4x3 h.g5.c487 (neg2 b18) (neg2 b22) (neg2 b58)
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : v 46 := u5x2 h.g41.c5530 b12 b122 b54 b62
  have b42 : ¬ v 42 := u4x2 h.g5.c431 (neg2 b18) (neg2 b22) (neg2 b46)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b63 : v 63 := u5x3 h.g20.c2797 b57 b61 b66 b68
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b14 : ¬ v 14 := u4x1 h.g4.c348 (neg2 b4) (neg2 b58) (neg2 b63)
  have b10 : ¬ v 10 := u4x1 h.g2.c206 (neg2 b4) (neg2 b18) (neg2 b21)
  exact u5x5 h.g10.c1090 b3 b10 b66 b14 b68

theorem d14318 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 17 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b11 : v 11 := u3x0 (d14309 v h) (neg2 b58) (neg2 b1)
  have b163 : ¬ v 163 := u3x0 (d14316 v h) (neg2 b58) (neg2 b1)
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b22 : ¬ v 22 := u3x0 (d14317 v h) (neg2 b58) (neg2 b1)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b38 : v 38 := u5x1 h.g42.c5646 b22 b163 b54 (neg2 b248)
  have b247 : v 247 := u4x3 h.g32.c4070 (neg2 b248) b245 b246
  have b33 : ¬ v 33 := u4x2 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b38)
  have b96 : v 96 := u2x1 h.g32.c4062 (neg2 b247)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d14319 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b22 : ¬ v 22 := u3x0 (d14317 v h) (neg2 b58) (neg2 b1)
  have b163 : ¬ v 163 := u3x0 (d14316 v h) (neg2 b58) (neg2 b1)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b11 : v 11 := u3x0 (d14309 v h) (neg2 b58) (neg2 b1)
  have b4 : v 4 := u3x0 (d14307 v h) (neg2 b58) (neg2 b1)
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b189 : ¬ v 189 := u4x0 (d7998 v h) b17 b57 b163
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b248 : ¬ v 248 := u4x0 (d14318 v h) b17 (neg2 b58) (neg2 b1)
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b62 : ¬ v 62 := u4x3 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58)
  have b127 : v 127 := u5x1 h.g42.c5593 b22 b163 b54 b62
  have b38 : v 38 := u5x1 h.g42.c5647 b22 b163 b54 b62
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b33 : ¬ v 33 := u4x2 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b38)
  have b35 : ¬ v 35 := u4x2 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b38)
  have b34 : ¬ v 34 := u4x2 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b38)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d14320 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 38 ∨ v 33 ∨ v 54 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b17 : v 17 := u3x0 (d14319 v h) (neg2 b58) (neg2 b1)
  have b22 : ¬ v 22 := u3x0 (d14317 v h) (neg2 b58) (neg2 b1)
  have b163 : ¬ v 163 := u3x0 (d14316 v h) (neg2 b58) (neg2 b1)
  have b18 : v 18 := u3x0 (d14314 v h) (neg2 b58) (neg2 b1)
  have b67 : v 67 := u3x0 (d14313 v h) (neg2 b58) (neg2 b1)
  have b11 : v 11 := u3x0 (d14309 v h) (neg2 b58) (neg2 b1)
  have b4 : v 4 := u3x0 (d14307 v h) (neg2 b58) (neg2 b1)
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b5 : v 5 := u5x3 (d14188 v h) (neg2 b67) (neg2 b17) (neg2 b49) (neg2 b1)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b55 : v 55 := u5x3 h.g19.c2517 b50 b69 b54 b72
  have b71 : v 71 := u5x3 h.g19.c2511 b50 b69 b54 b72
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b38)
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b73 : ¬ v 73 := u5x0 (d13776 v h) b198 b196 (neg2 b5) (neg2 b1)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b127 : v 127 := u5x1 h.g42.c5591 b22 b163 b54 b235
  have b34 : v 34 := u5x1 h.g35.c4435 b2 (neg2 b158) b50 b225
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b295 : ¬ v 295 := u3x0 h.g47.c6714 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b12 : ¬ v 12 := u4x1 h.g3.c263 (neg2 b4) (neg2 b34) (neg2 b38)
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b41 : ¬ v 41 := u7x2 (d9998 v h) (neg2 b11) (neg2 b6) b230 (neg2 b49) (neg2 b5) (neg2 b1)
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b94 : v 94 := u8x6 (d13500 v h) b96 b329 b249 (neg2 b67) b41 b3 b2
  exact u4x4 h.g50.c6992 (neg2 b94) b326 b327 b328

theorem d14321 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 113 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b17 : v 17 := u3x0 (d14319 v h) (neg2 b58) (neg2 b1)
  have b18 : v 18 := u3x0 (d14314 v h) (neg2 b58) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b67 : v 67 := u3x0 (d14313 v h) (neg2 b58) (neg2 b1)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b11 : v 11 := u3x0 (d14309 v h) (neg2 b58) (neg2 b1)
  have b4 : v 4 := u3x0 (d14307 v h) (neg2 b58) (neg2 b1)
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b71 : v 71 := u5x3 h.g17.c2186 b42 b69 b46 b72
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b63 : v 63 := u5x3 h.g20.c2797 b57 b61 b66 b68
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b14 : ¬ v 14 := u4x1 h.g4.c348 (neg2 b4) (neg2 b58) (neg2 b63)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b39 : ¬ v 39 := u4x1 h.g8.c684 (neg2 b34) (neg2 b58) (neg2 b63)
  exact u6x6 (d11343 v h) (neg2 b84) b250 b214 b178 b13 b39

theorem d14322 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 54 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b17 : v 17 := u3x0 (d14319 v h) (neg2 b58) (neg2 b1)
  have b22 : ¬ v 22 := u3x0 (d14317 v h) (neg2 b58) (neg2 b1)
  have b163 : ¬ v 163 := u3x0 (d14316 v h) (neg2 b58) (neg2 b1)
  have b18 : v 18 := u3x0 (d14314 v h) (neg2 b58) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b67 : v 67 := u3x0 (d14313 v h) (neg2 b58) (neg2 b1)
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b41 : ¬ v 41 := u4x0 (d14321 v h) b113 (neg2 b58) (neg2 b1)
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b5 : v 5 := u5x3 (d14188 v h) (neg2 b67) (neg2 b17) (neg2 b49) (neg2 b1)
  have b38 : ¬ v 38 := u6x1 (d14320 v h) (neg2 b49) b33 b54 (neg2 b58) (neg2 b1)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b235 : v 235 := u5x4 h.g42.c5645 b22 b38 b163 b54
  have b191 : ¬ v 191 := u2x0 h.g28.c3698 b90
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b234 : v 234 := u4x3 (d12728 v h) (neg2 b235) b231 b233
  have b193 : v 193 := u5x4 h.g28.c3722 (neg2 b194) b190 b191 b192
  have b92 : ¬ v 92 := u3x1 h.g31.c3986 (neg2 b234) b51
  exact u2x2 h.g28.c3714 (neg2 b193) b92

theorem d14323 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ v 54 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b307 : v 307 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b163 : ¬ v 163 := u3x0 (d14316 v h) (neg2 b58) (neg2 b1)
  have b22 : ¬ v 22 := u3x0 (d14317 v h) (neg2 b58) (neg2 b1)
  have b11 : v 11 := u3x0 (d14309 v h) (neg2 b58) (neg2 b1)
  have b33 : v 33 := u4x0 (d14322 v h) b54 (neg2 b58) (neg2 b1)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b235 : v 235 := u5x4 h.g42.c5645 b22 b38 b163 b54
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b4 : v 4 := u3x0 (d14307 v h) (neg2 b58) (neg2 b1)
  have b62 : v 62 := u5x4 h.g42.c5647 b22 b38 b163 b54
  have b12 : ¬ v 12 := u4x1 h.g4.c347 (neg2 b4) (neg2 b58) (neg2 b62)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b6 : v 6 := u5x0 (d9801 v h) b306 b3 (neg2 b199) (neg2 b235)
  have b17 : v 17 := u3x0 (d14319 v h) (neg2 b58) (neg2 b1)
  have b18 : v 18 := u3x0 (d14314 v h) (neg2 b58) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b41 : v 41 := u6x3 (d10728 v h) (neg2 b225) (neg2 b6) (neg2 b4) b3 (neg2 b199)
  have b46 : v 46 := u5x2 h.g41.c5525 b12 b122 (neg2 b212) b230
  exact u4x4 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41) (neg2 b46)

theorem d14324 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b22 : ¬ v 22 := u3x0 (d14317 v h) (neg2 b58) (neg2 b1)
  have b163 : ¬ v 163 := u3x0 (d14316 v h) (neg2 b58) (neg2 b1)
  have b11 : v 11 := u3x0 (d14309 v h) (neg2 b58) (neg2 b1)
  have b4 : v 4 := u3x0 (d14307 v h) (neg2 b58) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b33 : v 33 := u4x0 (d14322 v h) b54 (neg2 b58) (neg2 b1)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b62 : v 62 := u5x4 h.g42.c5647 b22 b38 b163 b54
  have b12 : ¬ v 12 := u4x1 h.g4.c347 (neg2 b4) (neg2 b58) (neg2 b62)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b307 : ¬ v 307 := u4x0 (d14323 v h) b54 (neg2 b58) (neg2 b1)
  have b248 : ¬ v 248 := u5x4 h.g42.c5646 b22 b38 b163 b54
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  exact u2x2 h.g48.c6818 (neg2 b308) b248

theorem d14325 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : v 11 := u3x0 (d14309 v h) (neg2 b58) (neg2 b1)
  have b18 : v 18 := u3x0 (d14314 v h) (neg2 b58) (neg2 b1)
  have b17 : v 17 := u3x0 (d14319 v h) (neg2 b58) (neg2 b1)
  have b54 : v 54 := u3x0 (d14324 v h) (neg2 b58) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b41 : v 41 := u5x2 h.g33.c4148 b3 b122 b49 b57
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b113 : v 113 := u4x1 (d14321 v h) (neg2 b41) (neg2 b58) (neg2 b1)
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b39 : ¬ v 39 := u4x1 h.g7.c622 (neg2 b33) (neg2 b41) (neg2 b47)
  exact u5x5 h.g15.c1867 b34 b69 b38 b39 b72

theorem d14326 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 46 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b58 : ¬ v 58 := u2x0 (d14325 v h) (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b87 : ¬ v 87 := u5x3 h.g17.c2189 b42 b69 b46 b72
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b95 : ¬ v 95 := u5x3 h.g20.c2794 b57 b61 b66 b68
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d14327 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 46 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x0 (d14325 v h) (neg2 b1)
  have b41 : v 41 := u5x2 (d13376 v h) b57 b3 b58 (neg2 b158)
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b42 : v 42 := u3x0 (d14326 v h) b46 (neg2 b1)
  have b33 : ¬ v 33 := u4x0 h.g7.c617 (neg2 b34) (neg2 b41) (neg2 b42)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b45 : ¬ v 45 := u6x0 (d14290 v h) (neg2 b34) b189 (neg2 b42) (neg2 b41) (neg2 b1)
  have b10 : v 10 := u5x0 h.g40.c5199 b122 b45 b194 b61
  have b225 : v 225 := u6x4 (d14292 v h) b189 (neg2 b42) (neg2 b41) b46 (neg2 b1)
  have b156 : ¬ v 156 := u5x0 (d14301 v h) (neg2 b225) b46 (neg2 b41) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b95 : ¬ v 95 := u5x3 h.g20.c2794 b57 b61 b66 b68
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b37 : v 37 := u5x1 h.g15.c1819 b33 b66 (neg2 b83) b68
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d14328 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 54 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : ¬ v 58 := u2x0 (d14325 v h) (neg2 b1)
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b41 : v 41 := u5x2 (d13376 v h) b57 b3 b58 (neg2 b158)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b42 : v 42 := u3x0 (d14326 v h) b46 (neg2 b1)
  have b225 : v 225 := u6x4 (d14292 v h) b189 (neg2 b42) (neg2 b41) b46 (neg2 b1)
  have b156 : ¬ v 156 := u5x0 (d14301 v h) (neg2 b225) b46 (neg2 b41) (neg2 b1)
  have b50 : v 50 := u4x0 (d10029 v h) (neg2 b225) b49 b2
  have b68 : v 68 := u3x0 (d14327 v h) b46 (neg2 b1)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b12 : ¬ v 12 := u4x1 h.g3.c319 (neg2 b4) (neg2 b50) (neg2 b54)
  have b230 : v 230 := u6x0 (d13390 v h) b194 b3 b12 (neg2 b11) (neg2 b1)
  have b62 : v 62 := u5x1 (d14315 v h) b194 b12 (neg2 b11) (neg2 b1)
  have b5 : v 5 := u5x2 (d14167 v h) (neg2 b230) (neg2 b62) (neg2 b11) (neg2 b1)
  exact u5x5 (d13392 v h) (neg2 b62) (neg2 b5) b58 (neg2 b11) (neg2 b1)

theorem d14329 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : ¬ v 58 := u2x0 (d14325 v h) (neg2 b1)
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b4 : v 4 := u4x1 (d13565 v h) (neg2 b68) b11 b2
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b225 : v 225 := u6x1 (d14231 v h) b189 (neg2 b4) (neg2 b12) b11 (neg2 b1)
  exact u5x5 h.g31.c3921 (neg2 b225) b221 b222 b223 b224

theorem d14330 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected z)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b61 : ¬ v 61 := u2x0 (d14135 v h) (neg2 b1)
  have b3 : ¬ v 3 := u2x0 (d14203 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b57 : ¬ v 57 := u2x0 (d14286 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x0 (d14325 v h) (neg2 b1)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b41 : v 41 := u5x2 (d13376 v h) b57 b3 b58 (neg2 b158)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b11 : v 11 := u2x0 (d14329 v h) (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b54 : ¬ v 54 := u3x1 (d14328 v h) (neg2 b11) (neg2 b1)
  have b42 : v 42 := u3x0 (d14326 v h) b46 (neg2 b1)
  have b68 : v 68 := u3x0 (d14327 v h) b46 (neg2 b1)
  have b225 : v 225 := u6x4 (d14292 v h) b189 (neg2 b42) (neg2 b41) b46 (neg2 b1)
  have b45 : ¬ v 45 := u6x0 (d14290 v h) (neg2 b34) b189 (neg2 b42) (neg2 b41) (neg2 b1)
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b156 : ¬ v 156 := u5x0 (d14301 v h) (neg2 b225) b46 (neg2 b41) (neg2 b1)
  have b10 : v 10 := u5x0 h.g40.c5199 b122 b45 b194 b61
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b9 : v 9 := u5x0 h.g39.c5154 b37 b153 b189 b61
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b62 : v 62 := u5x4 h.g41.c5530 b12 b122 b46 b54
  have b230 : v 230 := u5x4 h.g41.c5528 b12 b122 b46 b54
  have b5 : ¬ v 5 := u5x1 (d13392 v h) (neg2 b62) b58 (neg2 b11) (neg2 b1)
  exact u5x5 (d14167 v h) (neg2 b230) (neg2 b62) b5 (neg2 b11) (neg2 b1)

theorem d14331 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 := by
  apply Classical.byContradiction
  intro rejected
  have b273 : v 273 := Classical.byContradiction (fun z => rejected z)
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u2x2 (d8059 v h) (neg2 b273) b1

theorem d14332 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : v 113 := Classical.byContradiction (fun z => rejected z)
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u2x2 (d7937 v h) (neg2 b113) b1

theorem d14333 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 := by
  apply Classical.byContradiction
  intro rejected
  have b149 : v 149 := Classical.byContradiction (fun z => rejected z)
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u2x2 (d7945 v h) (neg2 b149) b1

theorem d14334 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 := by
  apply Classical.byContradiction
  intro rejected
  have b185 : v 185 := Classical.byContradiction (fun z => rejected z)
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u2x2 (d7952 v h) (neg2 b185) b1

theorem d14335 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 := by
  apply Classical.byContradiction
  intro rejected
  have b221 : v 221 := Classical.byContradiction (fun z => rejected z)
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u2x2 (d7959 v h) (neg2 b221) b1

theorem d14336 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 := by
  apply Classical.byContradiction
  intro rejected
  have b301 : v 301 := Classical.byContradiction (fun z => rejected z)
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u2x2 (d8067 v h) (neg2 b301) b1

theorem d14337 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected z)
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u2x2 (d8074 v h) (neg2 b329) b1

theorem d14338 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 := by
  apply Classical.byContradiction
  intro rejected
  have b357 : v 357 := Classical.byContradiction (fun z => rejected z)
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u2x2 (d8081 v h) (neg2 b357) b1

theorem d14339 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 306 ∨ v 3 ∨ v 2 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b220 : v 220 := u2x1 h.g53.c7241 (neg2 b359)
  have b9 : v 9 := u3x2 h.g53.c7246 (neg2 b359) (neg2 b208)
  have b10 : v 10 := u3x2 h.g48.c6815 (neg2 b307) (neg2 b208)
  have b16 : v 16 := u3x2 h.g48.c6817 (neg2 b307) (neg2 b220)
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d14340 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 307 ∨ ¬ v 10 ∨ v 12 ∨ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b307 : v 307 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b225 : ¬ v 225 := u5x0 (d14339 v h) b306 b3 b2 (neg2 b68)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b220 : ¬ v 220 := u3x1 h.g48.c6817 (neg2 b307) b16
  have b359 : ¬ v 359 := u2x0 h.g53.c7241 b220
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b230 : ¬ v 230 := u3x1 h.g53.c7251 (neg2 b360) b2
  have b46 : v 46 := u5x2 h.g41.c5525 b12 b122 (neg2 b212) b230
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  have b194 : v 194 := u5x3 h.g44.c6173 b16 b122 b48 (neg2 b256)
  have b56 : v 56 := u5x3 h.g44.c6178 b16 b122 b48 b230
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b53 : ¬ v 53 := u4x2 h.g2.c165 (neg2 b9) (neg2 b15) (neg2 b56)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b21 : v 21 := u5x0 h.g41.c5339 b37 b45 b53 (neg2 b244)
  have b18 : ¬ v 18 := u4x2 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b21)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  exact u5x5 h.g12.c1375 b18 b69 b22 b71 b24

theorem d14341 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 10 ∨ v 12 ∨ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b307 : v 307 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b225 : ¬ v 225 := u5x0 (d14339 v h) b306 b3 b2 (neg2 b68)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b15 : ¬ v 15 := u9x0 (d14340 v h) (neg2 b307) (neg2 b10) b12 b3 b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b16 : ¬ v 16 := u4x1 h.g3.c265 (neg2 b4) (neg2 b34) (neg2 b40)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b220 : ¬ v 220 := u3x1 h.g48.c6817 (neg2 b307) b16
  have b359 : ¬ v 359 := u2x0 h.g53.c7241 b220
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b276 : ¬ v 276 := u3x0 h.g46.c6560 (neg2 b256) b15
  have b255 : v 255 := u4x3 h.g33.c4120 (neg2 b256) b253 b254
  have b230 : ¬ v 230 := u3x1 h.g53.c7251 (neg2 b360) b2
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b95 : v 95 := u2x1 h.g33.c4112 (neg2 b255)
  have b46 : v 46 := u5x2 h.g41.c5525 b12 b122 (neg2 b212) b230
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b48 : v 48 := u5x2 h.g44.c6173 b16 b122 b194 (neg2 b256)
  have b41 : v 41 := u5x2 h.g33.c4140 b3 b122 b194 b230
  have b62 : ¬ v 62 := u4x3 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g8.c735 (neg2 b41) (neg2 b48) (neg2 b57)
  have b58 : v 58 := u5x0 h.g20.c2841 b69 b62 (neg2 b95) b64
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b59 : v 59 := u5x0 h.g21.c2976 b61 b62 (neg2 b95) b64
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b6 : ¬ v 6 := u4x1 h.g4.c344 (neg2 b4) (neg2 b58) (neg2 b59)
  have b35 : ¬ v 35 := u4x1 h.g8.c680 (neg2 b34) (neg2 b58) (neg2 b59)
  exact u5x5 h.g37.c4763 b6 b35 b43 b194 b230

theorem d14342 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 15 ∨ ¬ v 308 ∨ ¬ v 10 ∨ v 225 ∨ v 54 ∨ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b256 : ¬ v 256 := u3x1 h.g49.c6825 (neg2 b308) b16
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b275 : ¬ v 275 := u3x0 h.g46.c6552 (neg2 b220) b15
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  have b189 : ¬ v 189 := u3x1 h.g53.c7242 (neg2 b359) b1
  have b194 : ¬ v 194 := u3x1 h.g53.c7243 (neg2 b359) b2
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b91 : v 91 := u2x1 h.g30.c3880 (neg2 b219)
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b48 : v 48 := u5x2 h.g44.c6175 b16 b122 (neg2 b220) b230
  have b41 : v 41 := u5x2 h.g33.c4140 b3 b122 b194 b230
  have b56 : ¬ v 56 := u4x3 h.g8.c707 (neg2 b41) (neg2 b48) (neg2 b49)
  have b50 : v 50 := u5x0 h.g19.c2516 b69 b54 (neg2 b91) b56
  have b53 : ¬ v 53 := u4x3 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50)
  have b51 : v 51 := u5x0 h.g20.c2651 b53 b54 (neg2 b91) b56
  have b43 : ¬ v 43 := u4x1 h.g8.c702 (neg2 b41) (neg2 b49) (neg2 b51)
  have b6 : ¬ v 6 := u4x1 h.g3.c316 (neg2 b4) (neg2 b50) (neg2 b51)
  have b35 : ¬ v 35 := u4x1 h.g7.c652 (neg2 b34) (neg2 b50) (neg2 b51)
  exact u5x5 h.g37.c4763 b6 b35 b43 b194 b230

theorem d14343 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 16 ∨ v 15 ∨ v 225 ∨ v 153 ∨ v 2 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b220 : v 220 := u2x1 h.g53.c7241 (neg2 b359)
  have b189 : ¬ v 189 := u3x1 h.g53.c7242 (neg2 b359) b1
  have b40 : v 40 := u5x1 h.g44.c6130 b15 b153 (neg2 b220) b225
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  exact u4x4 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34) (neg2 b40)

theorem d14344 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 308 ∨ ¬ v 10 ∨ v 225 ∨ v 54 ∨ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b16 : v 16 := u10x0 (d14342 v h) b15 (neg2 b308) (neg2 b10) b225 b54 b3 b2 (neg2 b4) (neg2 b68)
  have b359 : ¬ v 359 := u7x0 (d14343 v h) (neg2 b16) b15 b225 b153 b2 (neg2 b4)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b276 : ¬ v 276 := u3x0 h.g46.c6560 (neg2 b256) b15
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  exact u4x4 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34) (neg2 b40)

theorem d14345 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 9 ∨ ¬ v 10 ∨ v 225 ∨ v 153 ∨ v 2 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b189 : ¬ v 189 := u3x1 h.g46.c6546 (neg2 b275) b1
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d14346 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 10 ∨ v 225 ∨ v 153 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u7x0 (d14345 v h) b9 (neg2 b10) b225 b153 b2 (neg2 b4)
  have b360 : ¬ v 360 := u4x1 (d13940 v h) b9 b275 b274
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b189 : ¬ v 189 := u3x1 h.g53.c7242 (neg2 b359) b1
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d14347 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 12 ∨ v 54 ∨ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b225 : ¬ v 225 := u5x0 (d14339 v h) b306 b3 b2 (neg2 b68)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b307 : ¬ v 307 := u8x0 (d14341 v h) (neg2 b10) b12 b3 b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b46 : v 46 := u5x2 h.g41.c5529 b12 b122 b54 (neg2 b248)
  have b15 : v 15 := u9x0 (d14344 v h) (neg2 b308) (neg2 b10) b225 b54 b3 b2 (neg2 b4) (neg2 b68)
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  have b9 : v 9 := u7x0 (d14346 v h) (neg2 b10) b225 b153 b2 (neg2 b4) (neg2 b68)
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b256 : ¬ v 256 := u3x1 h.g49.c6825 (neg2 b308) b16
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b220 : v 220 := u2x1 h.g53.c7241 (neg2 b359)
  have b189 : ¬ v 189 := u3x1 h.g53.c7242 (neg2 b359) b1
  have b230 : v 230 := u5x4 h.g44.c6175 b16 b122 b48 (neg2 b220)
  have b64 : v 64 := u5x4 h.g44.c6177 b16 b122 b48 (neg2 b220)
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b61 : ¬ v 61 := u4x2 h.g2.c193 (neg2 b9) (neg2 b15) (neg2 b64)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u5x0 h.g41.c5337 b37 b45 (neg2 b208) b61
  have b18 : ¬ v 18 := u4x2 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b21)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  exact u5x5 h.g12.c1375 b18 b69 b22 b71 b24

theorem d14348 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 15 ∨ ¬ v 16 ∨ v 72 ∨ v 71 ∨ v 69 ∨ v 2 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u4x2 h.g2.c209 (neg2 b4) (neg2 b16) (neg2 b24)
  exact u7x7 (d7557 v h) b71 b72 b18 b2 b69 (neg2 b24) (neg2 b15)

theorem d14349 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 15 ∨ ¬ v 16 ∨ v 72 ∨ v 71 ∨ v 69 ∨ ¬ v 4 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : ¬ v 58 := u4x2 h.g4.c349 (neg2 b4) (neg2 b16) (neg2 b64)
  have b62 : ¬ v 62 := u4x2 h.g2.c195 (neg2 b11) (neg2 b15) (neg2 b64)
  exact u5x5 h.g20.c2836 b58 b69 b62 b71 b72

theorem d14350 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 15 ∨ ¬ v 16 ∨ v 72 ∨ v 71 ∨ v 69 ∨ ¬ v 4 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : ¬ v 46 := u4x2 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b48)
  have b42 : ¬ v 42 := u4x2 h.g3.c293 (neg2 b4) (neg2 b16) (neg2 b48)
  exact u5x5 h.g17.c2186 b42 b69 b46 b71 b72

theorem d14351 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 56 ∨ ¬ v 16 ∨ v 72 ∨ v 71 ∨ v 69 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b24 : ¬ v 24 := u8x0 (d14348 v h) (neg2 b15) (neg2 b16) b72 b71 b69 b2 (neg2 b4)
  have b64 : ¬ v 64 := u8x0 (d14349 v h) (neg2 b15) (neg2 b16) b72 b71 b69 (neg2 b4) (neg2 b11)
  have b48 : ¬ v 48 := u8x0 (d14350 v h) (neg2 b15) (neg2 b16) b72 b71 b69 (neg2 b4) (neg2 b11)
  have b40 : v 40 := u5x1 h.g44.c6315 b24 b48 b56 b64
  have b34 : ¬ v 34 := u4x2 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b40)
  have b38 : ¬ v 38 := u4x2 h.g1.c111 (neg2 b11) (neg2 b15) (neg2 b40)
  exact u5x5 h.g15.c1861 b34 b69 b38 b71 b72

theorem d14352 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 54 ∨ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b225 : ¬ v 225 := u5x0 (d14339 v h) b306 b3 b2 (neg2 b68)
  have b10 : ¬ v 10 := u8x0 (d14347 v h) b12 b54 b3 b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b72 : ¬ v 72 := u5x4 h.g10.c1085 b3 b10 b66 b67
  have b16 : v 16 := u5x4 h.g10.c1104 b3 b10 b12 b67
  have b50 : v 50 := u5x0 h.g19.c2511 b69 b54 b71 b72
  have b56 : ¬ v 56 := u4x3 h.g3.c321 (neg2 b4) (neg2 b16) (neg2 b50)
  have b15 : ¬ v 15 := u9x0 (d14351 v h) b56 (neg2 b16) b72 b71 b69 b2 (neg2 b4) (neg2 b11)
  have b359 : ¬ v 359 := u7x0 (d14343 v h) (neg2 b16) b15 b225 b153 b2 (neg2 b4)
  have b40 : v 40 := u5x1 h.g44.c6133 b15 b153 b56 b225
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b34 : ¬ v 34 := u4x2 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b40)
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b276 : ¬ v 276 := u3x0 h.g46.c6560 (neg2 b256) b15
  exact u4x4 (d7787 v h) b1 b276 (neg2 b189) b274

theorem d14353 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 16 ∨ v 72 ∨ ¬ v 12 ∨ v 71 ∨ v 69 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u4x2 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b40)
  have b38 : ¬ v 38 := u4x2 h.g3.c279 (neg2 b12) (neg2 b16) (neg2 b40)
  exact u5x5 h.g15.c1861 b34 b69 b38 b71 b72

theorem d14354 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 12 ∨ v 54 ∨ v 71 ∨ v 67 ∨ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u5x4 h.g10.c1085 b3 b10 b66 b67
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b50 : v 50 := u5x0 h.g19.c2511 b69 b54 b71 b72
  have b15 : ¬ v 15 := u4x1 h.g0.c27 (neg2 b11) (neg2 b12) (neg2 b16)
  have b56 : ¬ v 56 := u4x3 h.g3.c321 (neg2 b4) (neg2 b16) (neg2 b50)
  have b40 : ¬ v 40 := u7x0 (d14353 v h) (neg2 b16) b72 (neg2 b12) b71 b69 (neg2 b4)
  have b64 : v 64 := u5x4 h.g44.c6135 b15 b40 b153 b56
  have b58 : ¬ v 58 := u4x2 h.g4.c349 (neg2 b4) (neg2 b16) (neg2 b64)
  have b62 : ¬ v 62 := u4x2 h.g4.c363 (neg2 b12) (neg2 b16) (neg2 b64)
  exact u5x5 h.g20.c2836 b58 b69 b62 b71 b72

theorem d14355 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b12 : v 12 := u7x0 (d14352 v h) b54 b3 b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b10 : v 10 := u9x0 (d14354 v h) (neg2 b12) b54 b71 b67 b3 b2 (neg2 b4) (neg2 b11)
  have b9 : ¬ v 9 := u4x0 h.g0.c23 (neg2 b11) (neg2 b10) (neg2 b12)
  have b225 : v 225 := u7x2 (d14346 v h) b9 (neg2 b10) b153 b2 (neg2 b4) (neg2 b68)
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  exact u3x3 h.g53.c7246 (neg2 b359) (neg2 b208) b9

theorem d14356 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 10 ∨ v 153 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b225 : v 225 := u7x2 (d14346 v h) b9 (neg2 b10) b153 b2 (neg2 b4) (neg2 b68)
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  exact u3x3 h.g53.c7246 (neg2 b359) (neg2 b208) b9

theorem d14357 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 45 ∨ ¬ v 46 ∨ v 53 ∨ ¬ v 54 ∨ v 67 ∨ v 66 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b56 : ¬ v 56 := u4x3 h.g2.c167 (neg2 b11) (neg2 b15) (neg2 b54)
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  have b49 : v 49 := u5x0 h.g19.c2468 b53 b66 b67 b56
  have b41 : v 41 := u5x0 h.g17.c2143 b45 b66 b67 b48
  exact u4x4 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49) (neg2 b54)

theorem d14358 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 248 ∨ v 225 ∨ v 12 ∨ ¬ v 9 ∨ ¬ v 54 ∨ v 67 ∨ ¬ v 115 ∨ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b53 : ¬ v 53 := u4x2 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b54)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b220 : v 220 := u2x1 h.g53.c7241 (neg2 b359)
  have b194 : ¬ v 194 := u3x1 h.g53.c7243 (neg2 b359) b2
  have b46 : v 46 := u5x2 h.g41.c5523 b12 b122 b194 (neg2 b248)
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b15 : ¬ v 15 := u8x0 (d14357 v h) b45 (neg2 b46) b53 (neg2 b54) b67 b66 (neg2 b11)
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b275 : ¬ v 275 := u3x0 h.g46.c6552 (neg2 b220) b15
  have b16 : ¬ v 16 := u7x1 (d14343 v h) (neg2 b359) b15 b225 b153 b2 (neg2 b4)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  have b41 : v 41 := u5x2 h.g33.c4140 b3 b122 b194 b230
  have b91 : v 91 := u2x1 h.g30.c3880 (neg2 b219)
  have b49 : ¬ v 49 := u4x2 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b54)
  exact u3x3 h.g23.c3215 (neg2 b115) (neg2 b91) b49

theorem d14359 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b54 : v 54 := u6x0 (d14355 v h) b3 b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b9 : v 9 := u6x0 (d14356 v h) (neg2 b10) b153 b2 (neg2 b4) (neg2 b68)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b307 : ¬ v 307 := u8x0 (d14341 v h) (neg2 b10) b12 b3 b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b225 : ¬ v 225 := u5x0 (d14339 v h) b306 b3 b2 (neg2 b68)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b359 : ¬ v 359 := u12x0 (d14358 v h) (neg2 b248) b225 b12 (neg2 b9) (neg2 b54) b67 (neg2 b115) b3 b2 (neg2 b4) (neg2 b11)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b16 : v 16 := u3x2 h.g49.c6825 (neg2 b308) (neg2 b256)
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b276 : ¬ v 276 := u3x0 h.g46.c6560 (neg2 b256) b15
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b40 : v 40 := u5x1 h.g44.c6128 b15 b153 b189 (neg2 b256)
  exact u4x4 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34) (neg2 b40)

theorem d14360 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 9 ∨ v 12 ∨ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b54 : v 54 := u6x0 (d14355 v h) b3 b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b53 : ¬ v 53 := u4x2 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b54)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b225 : ¬ v 225 := u5x0 (d14339 v h) b306 b3 b2 (neg2 b68)
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b10 : ¬ v 10 := u6x0 (d14359 v h) b3 b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b359 : ¬ v 359 := u7x0 (d14343 v h) (neg2 b16) b15 b225 b153 b2 (neg2 b4)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b230 : ¬ v 230 := u3x1 h.g53.c7251 (neg2 b360) b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6560 (neg2 b256) b15
  have b45 : v 45 := u5x2 h.g40.c5203 b10 b122 b53 b230
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b46 : ¬ v 46 := u4x3 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d14361 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 16 ∨ v 72 ∨ ¬ v 54 ∨ v 71 ∨ v 69 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b56 : ¬ v 56 := u4x3 h.g2.c167 (neg2 b11) (neg2 b15) (neg2 b54)
  exact u9x9 (d14351 v h) (neg2 b15) b56 (neg2 b16) b72 b71 b69 b2 (neg2 b4) (neg2 b11)

theorem d14362 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b54 : v 54 := u6x0 (d14355 v h) b3 b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b10 : ¬ v 10 := u6x0 (d14359 v h) b3 b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b72 : ¬ v 72 := u5x4 h.g10.c1085 b3 b10 b66 b67
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b15 : ¬ v 15 := u9x0 (d14361 v h) (neg2 b16) b72 (neg2 b54) b71 b69 b2 (neg2 b4) (neg2 b11)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b225 : ¬ v 225 := u5x0 (d14339 v h) b306 b3 b2 (neg2 b68)
  have b359 : ¬ v 359 := u7x0 (d14343 v h) (neg2 b16) b15 b225 b153 b2 (neg2 b4)
  have b9 : ¬ v 9 := u8x1 (d14360 v h) b15 b12 b3 b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b275 : v 275 := u4x2 (d13940 v h) b9 (neg2 b360) b274
  have b189 : ¬ v 189 := u3x1 h.g46.c6546 (neg2 b275) b1
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b40 : v 40 := u5x1 h.g44.c6128 b15 b153 b189 (neg2 b256)
  exact u4x4 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34) (neg2 b40)

theorem d14363 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b54 : v 54 := u6x0 (d14355 v h) b3 b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b10 : ¬ v 10 := u6x0 (d14359 v h) b3 b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b72 : ¬ v 72 := u5x4 h.g10.c1085 b3 b10 b66 b67
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b15 : ¬ v 15 := u9x0 (d14361 v h) (neg2 b16) b72 (neg2 b54) b71 b69 b2 (neg2 b4) (neg2 b11)
  have b12 : v 12 := u6x0 (d14362 v h) b3 b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b40 : ¬ v 40 := u7x0 (d14353 v h) (neg2 b16) b72 (neg2 b12) b71 b69 (neg2 b4)
  have b56 : ¬ v 56 := u4x3 h.g4.c335 (neg2 b12) (neg2 b16) (neg2 b54)
  have b64 : v 64 := u5x4 h.g44.c6135 b15 b40 b153 b56
  have b58 : ¬ v 58 := u4x2 h.g4.c349 (neg2 b4) (neg2 b16) (neg2 b64)
  have b62 : ¬ v 62 := u4x2 h.g4.c363 (neg2 b12) (neg2 b16) (neg2 b64)
  exact u5x5 h.g20.c2836 b58 b69 b62 b71 b72

theorem d14365 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 15 ∨ v 2 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  exact u2x2 h.g53.c7241 (neg2 b359) b220

theorem d14366 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 16 ∨ v 15 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b225 : ¬ v 225 := u4x0 (d14365 v h) b15 b2 (neg2 b68)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b359 : ¬ v 359 := u7x0 (d14343 v h) (neg2 b16) b15 b225 b153 b2 (neg2 b4)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b276 : ¬ v 276 := u3x0 h.g46.c6560 (neg2 b256) b15
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b40 : v 40 := u5x1 h.g44.c6128 b15 b153 b189 (neg2 b256)
  exact u4x4 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34) (neg2 b40)

theorem d14367 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 15 ∨ v 2 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b359 : ¬ v 359 := u3x0 h.g53.c7242 (neg2 b189) b1
  have b276 : v 276 := u4x1 (d7787 v h) b1 (neg2 b189) b274
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b256 : ¬ v 256 := u3x1 h.g46.c6560 (neg2 b276) b15
  exact u2x2 h.g53.c7249 (neg2 b360) b256

theorem d14368 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 156 ∨ ¬ v 151 ∨ ¬ v 3 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b151 : v 151 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : v 57 := u3x2 h.g25.c3448 (neg2 b151) (neg2 b95)
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  exact u4x4 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b57) (neg2 b58)

theorem d14369 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 15 ∨ ¬ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b149 : ¬ v 149 := u1x0 (d14333 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b225 : ¬ v 225 := u4x0 (d14365 v h) b15 b2 (neg2 b68)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b189 : ¬ v 189 := u4x0 (d14367 v h) b15 b2 (neg2 b68)
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b152 : ¬ v 152 := u3x0 h.g25.c3450 (neg2 b68) b1
  have b153 : v 153 := u6x0 (d14366 v h) (neg2 b16) b15 b2 (neg2 b4) (neg2 b68)
  have b40 : ¬ v 40 := u4x3 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34)
  have b48 : v 48 := u5x2 h.g44.c6145 b15 b40 b189 b225
  have b184 : ¬ v 184 := u5x2 h.g44.c6136 b15 b40 b189 b225
  have b41 : ¬ v 41 := u4x2 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b48)
  have b42 : ¬ v 42 := u4x2 h.g3.c293 (neg2 b4) (neg2 b16) (neg2 b48)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b150 : ¬ v 150 := u2x0 h.g25.c3433 b86
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b151 : v 151 := u5x3 h.g25.c3457 (neg2 b153) b149 b150 b152
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b87 : v 87 := u2x1 h.g25.c3441 (neg2 b151)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b254 : ¬ v 254 := u3x0 h.g33.c4109 (neg2 b82) b40
  have b218 : ¬ v 218 := u3x0 h.g30.c3877 (neg2 b82) b40
  have b95 : ¬ v 95 := u5x0 (d14368 v h) (neg2 b156) (neg2 b151) (neg2 b3) (neg2 b4)
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  have b91 : v 91 := u2x1 h.g30.c3880 (neg2 b219)
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b49 : v 49 := u3x2 h.g25.c3447 (neg2 b151) (neg2 b91)
  exact u4x4 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b49) (neg2 b50)

theorem d14370 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 91 ∨ ¬ v 153 ∨ v 33 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b149 : ¬ v 149 := u1x0 (d14333 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b152 : ¬ v 152 := u3x0 h.g25.c3450 (neg2 b68) b1
  have b151 : ¬ v 151 := u3x0 h.g25.c3447 (neg2 b91) b49
  have b115 : ¬ v 115 := u3x0 h.g23.c3215 (neg2 b91) b49
  have b150 : v 150 := u5x2 h.g25.c3457 (neg2 b153) b149 b151 b152
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : ¬ v 82 := u3x1 h.g25.c3438 (neg2 b150) b33
  exact u2x2 h.g23.c3201 (neg2 b114) b82

theorem d14371 (v : Nat → Prop) (h : Inputs v) : v 256 ∨ ¬ v 153 ∨ v 15 ∨ ¬ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : ¬ v 256 := fun z => rejected (Or.inl z)
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b16 : ¬ v 16 := u6x0 (d14369 v h) b15 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b225 : ¬ v 225 := u4x0 (d14365 v h) b15 b2 (neg2 b68)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b189 : ¬ v 189 := u4x0 (d14367 v h) b15 b2 (neg2 b68)
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b275 : ¬ v 275 := u3x0 h.g46.c6552 (neg2 b220) b15
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  have b194 : ¬ v 194 := u3x1 h.g53.c7243 (neg2 b359) b2
  have b276 : v 276 := u4x2 (d8590 v h) b1 (neg2 b153) b275
  have b91 : v 91 := u2x1 h.g30.c3880 (neg2 b219)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b49 : v 49 := u5x0 (d14370 v h) (neg2 b91) (neg2 b153) b33 (neg2 b68)
  have b50 : ¬ v 50 := u4x3 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b49)
  have b156 : ¬ v 156 := u3x0 h.g25.c3480 (neg2 b91) b50
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : ¬ v 41 := u4x2 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b42)
  have b40 : ¬ v 40 := u4x1 h.g7.c629 (neg2 b34) (neg2 b42) (neg2 b48)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b83 : ¬ v 83 := u3x1 h.g30.c3885 (neg2 b219) b40
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d14372 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 48 ∨ ¬ v 255 ∨ ¬ v 153 ∨ v 33 ∨ ¬ v 34 ∨ v 101 ∨ v 152 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b255 : v 255 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b149 : ¬ v 149 := u1x0 (d14333 v h) 
  have b40 : v 40 := u3x2 h.g33.c4117 (neg2 b255) (neg2 b83)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b42 : ¬ v 42 := u4x2 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b48)
  have b150 : v 150 := u5x2 h.g25.c3457 (neg2 b153) b149 b151 b152
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  exact u2x2 h.g25.c3433 (neg2 b150) b86

theorem d14373 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ v 15 ∨ ¬ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b149 : ¬ v 149 := u1x0 (d14333 v h) 
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b16 : ¬ v 16 := u6x0 (d14369 v h) b15 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b225 : ¬ v 225 := u4x0 (d14365 v h) b15 b2 (neg2 b68)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b189 : ¬ v 189 := u4x0 (d14367 v h) b15 b2 (neg2 b68)
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b152 : ¬ v 152 := u3x0 h.g25.c3450 (neg2 b68) b1
  have b256 : v 256 := u7x0 (d14371 v h) (neg2 b153) b15 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b276 : ¬ v 276 := u3x0 h.g46.c6560 (neg2 b256) b15
  have b255 : v 255 := u4x3 h.g33.c4120 (neg2 b256) b253 b254
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b95 : v 95 := u2x1 h.g33.c4112 (neg2 b255)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b48 : v 48 := u5x2 h.g44.c6173 b16 b122 b194 (neg2 b256)
  have b83 : ¬ v 83 := u8x0 (d14372 v h) (neg2 b48) (neg2 b255) (neg2 b153) b33 (neg2 b34) b101 b152
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b150 : ¬ v 150 := u3x0 h.g25.c3438 (neg2 b82) b33
  have b151 : v 151 := u5x3 h.g25.c3457 (neg2 b153) b149 b150 b152
  have b156 : ¬ v 156 := u5x1 (d14368 v h) (neg2 b95) (neg2 b151) (neg2 b3) (neg2 b4)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : v 41 := u3x2 h.g23.c3206 (neg2 b114) (neg2 b86)
  exact u4x4 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41) (neg2 b42)

theorem d14374 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 95 ∨ v 15 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b225 : ¬ v 225 := u4x0 (d14365 v h) b15 b2 (neg2 b68)
  have b189 : ¬ v 189 := u4x0 (d14367 v h) b15 b2 (neg2 b68)
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b153 : ¬ v 153 := u6x0 (d14373 v h) b15 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b16 : ¬ v 16 := u6x0 (d14369 v h) b15 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b308 : ¬ v 308 := u3x0 h.g49.c6825 (neg2 b256) b16
  have b276 : ¬ v 276 := u3x0 h.g46.c6560 (neg2 b256) b15
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b48 : v 48 := u5x2 h.g44.c6173 b16 b122 b194 (neg2 b256)
  have b359 : ¬ v 359 := u2x0 h.g53.c7241 b220
  have b42 : ¬ v 42 := u4x2 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b48)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b230 : ¬ v 230 := u3x1 h.g53.c7251 (neg2 b360) b2
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b64 : ¬ v 64 := u4x3 h.g8.c685 (neg2 b34) (neg2 b40) (neg2 b58)
  have b62 : ¬ v 62 := u4x3 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58)
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b61 : v 61 := u5x1 h.g20.c2793 b57 b66 b67 b64
  have b138 : ¬ v 138 := u3x0 h.g24.c3365 (neg2 b95) b62
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b307 : ¬ v 307 := u3x0 h.g48.c6815 (neg2 b208) b10
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b84 : ¬ v 84 := u5x4 h.g15.c1817 b33 b37 b66 b67
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b355 : ¬ v 355 := u3x0 h.g53.c7214 (neg2 b176) b62
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b216 : v 216 := u2x1 h.g53.c7216 (neg2 b356)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b14 : ¬ v 14 := u4x3 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12)
  exact u7x7 (d14008 v h) (neg2 b9) b194 (neg2 b45) b14 (neg2 b13) (neg2 b61) b122

theorem d14375 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 15 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b225 : ¬ v 225 := u4x0 (d14365 v h) b15 b2 (neg2 b68)
  have b189 : ¬ v 189 := u4x0 (d14367 v h) b15 b2 (neg2 b68)
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b153 : ¬ v 153 := u6x0 (d14373 v h) b15 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b16 : ¬ v 16 := u6x0 (d14369 v h) b15 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b256 : ¬ v 256 := u8x0 (d14374 v h) (neg2 b95) b15 (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b275 : ¬ v 275 := u3x0 h.g46.c6552 (neg2 b220) b15
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  have b194 : ¬ v 194 := u3x1 h.g53.c7243 (neg2 b359) b2
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b64 : v 64 := u3x2 h.g30.c3887 (neg2 b219) (neg2 b95)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b58 : ¬ v 58 := u4x2 h.g8.c685 (neg2 b34) (neg2 b40) (neg2 b64)
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b156 : ¬ v 156 := u3x0 h.g25.c3481 (neg2 b95) b58
  have b42 : ¬ v 42 := u4x2 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b48)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  exact u2x2 h.g25.c3466 (neg2 b155) b86

theorem d14376 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b145 : ¬ v 145 := u2x0 (d7944 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b225 : ¬ v 225 := u4x0 (d14365 v h) b15 b2 (neg2 b68)
  have b189 : ¬ v 189 := u4x0 (d14367 v h) b15 b2 (neg2 b68)
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b16 : ¬ v 16 := u6x0 (d14369 v h) b15 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b71 : ¬ v 71 := u7x0 (d13453 v h) b145 b217 b16 b253 b254 b2
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b153 : ¬ v 153 := u6x0 (d14373 v h) b15 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b95 : ¬ v 95 := u7x0 (d14375 v h) b15 (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b307 : ¬ v 307 := u3x0 h.g48.c6817 (neg2 b220) b16
  have b275 : ¬ v 275 := u3x0 h.g46.c6552 (neg2 b220) b15
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  have b194 : ¬ v 194 := u3x1 h.g53.c7243 (neg2 b359) b2
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b91 : v 91 := u2x1 h.g30.c3880 (neg2 b219)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b42 : ¬ v 42 := u4x2 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b48)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b54 : ¬ v 54 := u4x3 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  have b56 : ¬ v 56 := u4x3 h.g7.c657 (neg2 b34) (neg2 b40) (neg2 b50)
  have b174 : ¬ v 174 := u3x0 h.g27.c3596 (neg2 b91) b54
  have b138 : ¬ v 138 := u3x0 h.g24.c3364 (neg2 b91) b54
  have b53 : v 53 := u5x1 h.g19.c2486 b49 b54 b67 b56
  have b10 : ¬ v 10 := u4x1 h.g3.c318 (neg2 b4) (neg2 b50) (neg2 b53)
  have b37 : ¬ v 37 := u4x1 h.g7.c654 (neg2 b34) (neg2 b50) (neg2 b53)
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b84 : ¬ v 84 := u5x4 h.g15.c1817 b33 b37 b66 b67
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b46 : ¬ v 46 := u4x3 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45)
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b96 : v 96 := u2x1 h.g32.c4037 (neg2 b243)
  have b72 : ¬ v 72 := u3x1 h.g32.c4039 (neg2 b243) b10
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b85 : ¬ v 85 := u5x1 h.g17.c2213 b42 b46 b71 b72
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b175 : v 175 := u4x3 h.g27.c3606 (neg2 b176) b173 b174
  have b62 : v 62 := u3x2 h.g27.c3605 (neg2 b175) (neg2 b96)
  have b61 : ¬ v 61 := u4x2 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b62)
  have b57 : ¬ v 57 := u4x2 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b62)
  exact u5x5 h.g20.c2792 b57 b61 b66 b67 (neg2 b96)

theorem d14377 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 40 ∨ v 230 ∨ v 225 ∨ v 67 ∨ ¬ v 156 ∨ ¬ v 48 ∨ v 194 ∨ v 189 ∨ ¬ v 34 ∨ ¬ v 15 ∨ ¬ v 12 ∨ ¬ v 3 ∨ v 122 ∨ ¬ v 4 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b54 : ¬ v 54 := u4x3 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  have b56 : ¬ v 56 := u4x3 h.g7.c657 (neg2 b34) (neg2 b40) (neg2 b50)
  have b153 : ¬ v 153 := u5x2 (d14370 v h) b49 (neg2 b91) b33 (neg2 b68)
  have b53 : v 53 := u5x1 h.g19.c2486 b49 b54 b67 b56
  have b10 : ¬ v 10 := u4x1 h.g3.c318 (neg2 b4) (neg2 b50) (neg2 b53)
  have b37 : ¬ v 37 := u4x1 h.g7.c654 (neg2 b34) (neg2 b50) (neg2 b53)
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  exact u4x4 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b45) (neg2 b48)

theorem d14378 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 72 ∨ v 242 ∨ ¬ v 244 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  exact u4x4 h.g32.c4045 (neg2 b244) b241 b242 b243

theorem d14379 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 242 ∨ ¬ v 244 ∨ v 86 ∨ ¬ v 34 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b149 : ¬ v 149 := u1x0 (d14333 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b150 : ¬ v 150 := u2x0 h.g25.c3433 b86
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b152 : ¬ v 152 := u3x0 h.g25.c3450 (neg2 b68) b1
  have b9 : ¬ v 9 := u4x0 h.g0.c23 (neg2 b11) (neg2 b10) (neg2 b12)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b153 : v 153 := u6x2 (d14356 v h) b9 (neg2 b10) b2 (neg2 b4) (neg2 b68)
  have b84 : ¬ v 84 := u5x4 h.g15.c1817 b33 b37 b66 b67
  have b241 : v 241 := u4x1 h.g32.c4045 (neg2 b244) b242 b243
  have b151 : v 151 := u5x3 h.g25.c3457 (neg2 b153) b149 b150 b152
  have b82 : ¬ v 82 := u3x1 h.g32.c4026 (neg2 b241) b37
  have b83 : ¬ v 83 := u3x1 h.g25.c3446 (neg2 b151) b33
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d14380 (v : Nat → Prop) (h : Inputs v) : v 242 ∨ ¬ v 276 ∨ v 86 ∨ ¬ v 48 ∨ v 194 ∨ ¬ v 34 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b242 : ¬ v 242 := fun z => rejected (Or.inl z)
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b15 : v 15 := u6x0 (d14376 v h) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b10 : ¬ v 10 := u10x0 (d14379 v h) b242 (neg2 b244) b86 (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b9 : ¬ v 9 := u4x0 h.g1.c137 (neg2 b15) (neg2 b45) (neg2 b48)
  exact u3x3 h.g32.c4038 (neg2 b243) (neg2 b68) b9

theorem d14381 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 86 ∨ ¬ v 48 ∨ ¬ v 359 ∨ ¬ v 34 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b149 : ¬ v 149 := u1x0 (d14333 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b15 : v 15 := u6x0 (d14376 v h) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b46 : ¬ v 46 := u4x2 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b48)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b246 : ¬ v 246 := u3x0 h.g32.c4060 (neg2 b87) b46
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b150 : ¬ v 150 := u2x0 h.g25.c3433 b86
  have b194 : ¬ v 194 := u3x1 h.g53.c7243 (neg2 b359) b2
  have b189 : ¬ v 189 := u3x1 h.g53.c7242 (neg2 b359) b1
  have b220 : v 220 := u2x1 h.g53.c7241 (neg2 b359)
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b152 : ¬ v 152 := u3x0 h.g25.c3450 (neg2 b68) b1
  have b225 : ¬ v 225 := u3x1 h.g46.c6554 (neg2 b276) b1
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b242 : v 242 := u11x0 (d14380 v h) (neg2 b276) b86 (neg2 b48) b194 (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b95 : v 95 := u2x1 h.g32.c4029 (neg2 b242)
  have b45 : v 45 := u3x2 h.g32.c4035 (neg2 b242) (neg2 b87)
  have b151 : ¬ v 151 := u5x2 (d14368 v h) (neg2 b95) (neg2 b156) (neg2 b3) (neg2 b4)
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b9 : ¬ v 9 := u4x0 h.g1.c137 (neg2 b15) (neg2 b45) (neg2 b48)
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b62 : ¬ v 62 := u4x3 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b115 : ¬ v 115 := u3x0 h.g23.c3216 (neg2 b95) b57
  have b40 : ¬ v 40 := u4x1 h.g7.c641 (neg2 b37) (neg2 b45) (neg2 b48)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b318 : ¬ v 318 := u3x0 h.g49.c6908 (neg2 b220) b40
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b319 : ¬ v 319 := u2x0 h.g50.c6909 b248
  have b317 : v 317 := u4x1 h.g50.c6917 (neg2 b82) b318 b319
  have b176 : v 176 := u2x1 h.g49.c6893 (neg2 b317)
  have b355 : ¬ v 355 := u3x0 h.g53.c7214 (neg2 b176) b62
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b216 : v 216 := u2x1 h.g53.c7216 (neg2 b356)
  have b13 : v 13 := u3x2 h.g53.c7248 (neg2 b359) (neg2 b216)
  have b14 : v 14 := u7x2 (d13516 v h) b194 b230 b16 (neg2 b13) (neg2 b15) b122
  exact u4x4 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12) (neg2 b14)

theorem d14382 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 48 ∨ ¬ v 359 ∨ ¬ v 34 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b15 : v 15 := u6x0 (d14376 v h) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b46 : ¬ v 46 := u4x2 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b48)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b276 : ¬ v 276 := u10x0 (d14381 v h) b86 (neg2 b48) (neg2 b359) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b9 : v 9 := u3x2 h.g53.c7246 (neg2 b359) (neg2 b208)
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b45 : ¬ v 45 := u4x2 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b48)
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b72 : v 72 := u5x4 h.g18.c2243 b42 b45 b46 (neg2 b87)
  have b206 : ¬ v 206 := u3x0 h.g29.c3803 (neg2 b87) b45
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  exact u4x4 h.g29.c3813 (neg2 b208) b205 b206 b207

theorem d14383 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 230 ∨ ¬ v 61 ∨ v 45 ∨ v 40 ∨ v 41 ∨ v 33 ∨ ¬ v 34 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  have b58 : ¬ v 58 := u4x2 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b61)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : v 227 := u7x5 (d14030 v h) (neg2 b156) b58 (neg2 b230) b45 b41 b2
  exact u2x2 h.g31.c3930 (neg2 b227) b94

theorem d14384 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 48 ∨ ¬ v 359 ∨ ¬ v 34 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b220 : v 220 := u2x1 h.g53.c7241 (neg2 b359)
  have b42 : v 42 := u9x0 (d14382 v h) (neg2 b48) (neg2 b359) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b40 : ¬ v 40 := u4x1 h.g7.c629 (neg2 b34) (neg2 b42) (neg2 b48)
  have b346 : ¬ v 346 := u3x0 h.g52.c7140 (neg2 b220) b40
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b41 : ¬ v 41 := u4x2 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b42)
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b194 : ¬ v 194 := u3x1 h.g53.c7243 (neg2 b359) b2
  have b189 : ¬ v 189 := u3x1 h.g53.c7242 (neg2 b359) b1
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b15 : v 15 := u6x0 (d14376 v h) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b9 : v 9 := u3x2 h.g53.c7246 (neg2 b359) (neg2 b208)
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b45 : ¬ v 45 := u4x2 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b48)
  have b61 : v 61 := u5x4 h.g40.c5199 b10 b122 b45 b194
  have b230 : v 230 := u5x4 h.g40.c5197 b10 b122 b45 b194
  have b321 : ¬ v 321 := u3x0 h.g50.c6931 (neg2 b208) b45
  have b156 : ¬ v 156 := u9x0 (d14383 v h) (neg2 b230) (neg2 b61) b45 b40 b41 b33 (neg2 b34) b2
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b345 : v 345 := u11x2 (d14081 v h) (neg2 b86) b41 b113 b321 b116 (neg2 b34) b194 b346 (neg2 b4) b2
  have b322 : v 322 := u4x3 h.g50.c6942 (neg2 b86) b320 b321
  have b180 : v 180 := u2x1 h.g52.c7125 (neg2 b345)
  have b153 : ¬ v 153 := u3x1 h.g52.c7126 (neg2 b345) b33
  have b225 : ¬ v 225 := u3x1 h.g50.c6935 (neg2 b322) b41
  have b14 : v 14 := u3x1 (d12719 v h) (neg2 b180) b261
  have b13 : ¬ v 13 := u4x1 h.g0.c26 (neg2 b11) (neg2 b12) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d14385 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 359 ∨ ¬ v 34 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b194 : ¬ v 194 := u3x1 h.g53.c7243 (neg2 b359) b2
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b42 : v 42 := u9x0 (d14382 v h) (neg2 b48) (neg2 b359) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b41 : ¬ v 41 := u4x2 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b42)
  have b40 : ¬ v 40 := u4x1 h.g7.c629 (neg2 b34) (neg2 b42) (neg2 b48)
  have b208 : ¬ v 208 := u9x0 (d14384 v h) (neg2 b48) (neg2 b359) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b86 : v 86 := u10x1 (d14381 v h) (neg2 b276) (neg2 b48) (neg2 b359) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  have b10 : ¬ v 10 := u4x1 h.g3.c262 (neg2 b4) (neg2 b34) (neg2 b37)
  have b45 : ¬ v 45 := u4x3 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42)
  exact u5x5 h.g40.c5198 b10 b122 b45 b194 (neg2 b244)

theorem d14386 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 41 ∨ v 40 ∨ ¬ v 45 ∨ v 33 ∨ ¬ v 34 ∨ v 2 ∨ v 116 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b37 : ¬ v 37 := u4x1 h.g7.c626 (neg2 b34) (neg2 b42) (neg2 b45)
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  exact u5x5 h.g15.c1818 b33 b37 b66 b67 b40

theorem d14387 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 40 ∨ ¬ v 45 ∨ ¬ v 230 ∨ v 349 ∨ v 33 ∨ ¬ v 34 ∨ v 2 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b86 : ¬ v 86 := u8x0 (d14386 v h) b41 b40 (neg2 b45) b33 (neg2 b34) b2 b116
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b350 : v 350 := u4x3 h.g53.c7174 (neg2 b87) b348 b349
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  have b42 : v 42 := u3x2 h.g52.c7168 (neg2 b350) (neg2 b230)
  exact u4x4 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42) (neg2 b45)

theorem d14388 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 46 ∨ v 48 ∨ ¬ v 220 ∨ v 16 ∨ v 2 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b219 : ¬ v 219 := u3x0 h.g30.c3886 (neg2 b87) b48
  have b69 : v 69 := u5x1 h.g17.c2191 b42 b46 (neg2 b87) b48
  have b217 : v 217 := u4x1 h.g30.c3888 (neg2 b220) b218 b219
  exact u3x3 h.g30.c3866 (neg2 b217) (neg2 b69) b16

theorem d14389 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 34 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b15 : v 15 := u6x0 (d14376 v h) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b220 : v 220 := u2x1 h.g53.c7241 (neg2 b359)
  have b194 : ¬ v 194 := u3x1 h.g53.c7243 (neg2 b359) b2
  have b48 : ¬ v 48 := u8x0 (d14385 v h) (neg2 b359) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b349 : ¬ v 349 := u3x0 h.g52.c7165 (neg2 b220) b48
  have b230 : v 230 := u5x4 h.g44.c6175 b16 b122 b48 (neg2 b220)
  have b64 : v 64 := u5x4 h.g44.c6177 b16 b122 b48 (neg2 b220)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b62 : ¬ v 62 := u4x2 h.g2.c195 (neg2 b11) (neg2 b15) (neg2 b64)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b9 : v 9 := u3x2 h.g53.c7246 (neg2 b359) (neg2 b208)
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b61 : ¬ v 61 := u4x2 h.g2.c193 (neg2 b9) (neg2 b15) (neg2 b64)
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b45 : v 45 := u5x2 h.g40.c5199 b10 b122 b194 b61
  have b46 : ¬ v 46 := u4x3 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45)
  have b42 : v 42 := u7x0 (d14388 v h) b46 b48 (neg2 b220) b16 b2 (neg2 b68)
  have b41 : ¬ v 41 := u4x2 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b42)
  have b40 : v 40 := u9x1 (d14387 v h) b41 (neg2 b45) (neg2 b230) b349 b33 (neg2 b34) b2 (neg2 b68)
  have b58 : ¬ v 58 := u4x2 h.g8.c685 (neg2 b34) (neg2 b40) (neg2 b64)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b228 : v 228 := u5x3 h.g31.c3954 (neg2 b230) b226 b227 b229
  have b95 : v 95 := u2x1 h.g31.c3938 (neg2 b228)
  have b206 : ¬ v 206 := u3x0 h.g29.c3804 (neg2 b95) b61
  have b72 : v 72 := u5x4 h.g21.c2893 b58 b61 b62 (neg2 b95)
  have b207 : v 207 := u4x3 h.g29.c3813 (neg2 b208) b205 b206
  exact u3x3 h.g29.c3807 (neg2 b207) (neg2 b72) b10

theorem d14390 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 46 ∨ v 62 ∨ v 58 ∨ ¬ v 93 ∨ ¬ v 360 ∨ v 38 ∨ ¬ v 15 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b360 : v 360 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b230 : ¬ v 230 := u3x1 h.g53.c7251 (neg2 b360) b2
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b194 : v 194 := u5x3 h.g44.c6172 b16 b122 b48 b230
  have b56 : v 56 := u5x3 h.g44.c6178 b16 b122 b48 b230
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b300 : ¬ v 300 := u3x0 h.g48.c6754 (neg2 b194) b58
  have b54 : ¬ v 54 := u4x2 h.g2.c167 (neg2 b11) (neg2 b15) (neg2 b56)
  have b9 : v 9 := u4x0 (d13940 v h) (neg2 b360) b275 b274
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  have b22 : v 22 := u5x0 h.g42.c5665 b38 b46 b54 b62
  have b136 : v 136 := u2x1 h.g48.c6736 (neg2 b298)
  have b18 : ¬ v 18 := u4x2 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b22)
  have b21 : ¬ v 21 := u4x2 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b22)
  have b265 : ¬ v 265 := u3x0 h.g45.c6467 (neg2 b136) b21
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : ¬ v 267 := u3x0 h.g45.c6481 (neg2 b194) b18
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d14391 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 93 ∨ ¬ v 34 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b57)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b359 : ¬ v 359 := u7x0 (d14389 v h) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b15 : v 15 := u6x0 (d14376 v h) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b46 : ¬ v 46 := u4x3 h.g3.c291 (neg2 b4) (neg2 b12) (neg2 b42)
  have b37 : ¬ v 37 := u4x1 h.g7.c626 (neg2 b34) (neg2 b42) (neg2 b45)
  have b10 : ¬ v 10 := u4x1 h.g3.c290 (neg2 b4) (neg2 b42) (neg2 b45)
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b48 : v 48 := u12x0 (d14390 v h) b46 b62 b58 (neg2 b93) (neg2 b360) b38 (neg2 b15) (neg2 b12) b2 (neg2 b4) (neg2 b11)
  have b9 : ¬ v 9 := u4x0 h.g1.c137 (neg2 b15) (neg2 b45) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g7.c629 (neg2 b34) (neg2 b42) (neg2 b48)
  have b207 : ¬ v 207 := u3x0 h.g29.c3806 (neg2 b68) b9
  have b275 : v 275 := u4x2 (d13940 v h) b9 (neg2 b360) b274
  have b67 : v 67 := u5x3 h.g15.c1818 b33 b37 b66 b40
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  exact u4x4 h.g29.c3813 (neg2 b208) b205 b206 b207

theorem d14392 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 318 ∨ v 194 ∨ v 175 ∨ ¬ v 48 ∨ v 41 ∨ v 67 ∨ ¬ v 156 ∨ v 173 ∨ v 230 ∨ v 225 ∨ ¬ v 256 ∨ ¬ v 34 ∨ ¬ v 15 ∨ ¬ v 12 ∨ ¬ v 3 ∨ v 122 ∨ ¬ v 4 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b175 : ¬ v 175 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b185 : ¬ v 185 := u1x0 (d14334 v h) 
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b187 : ¬ v 187 := u3x0 h.g28.c3679 (neg2 b87) b41
  have b188 : ¬ v 188 := u3x0 h.g28.c3682 (neg2 b68) b1
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b186 : ¬ v 186 := u3x0 h.g28.c3670 (neg2 b82) b33
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b40 : ¬ v 40 := u16x1 (d14377 v h) (neg2 b91) b230 b225 b67 (neg2 b156) (neg2 b48) b194 b189 (neg2 b34) (neg2 b15) (neg2 b12) (neg2 b3) b122 (neg2 b4) (neg2 b68)
  have b54 : ¬ v 54 := u4x3 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b50)
  have b319 : ¬ v 319 := u3x0 h.g50.c6916 (neg2 b256) b40
  have b174 : ¬ v 174 := u3x0 h.g27.c3596 (neg2 b91) b54
  have b317 : v 317 := u4x1 h.g50.c6917 (neg2 b82) b318 b319
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  exact u2x2 h.g49.c6893 (neg2 b317) b176

theorem d14393 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 41 ∨ ¬ v 45 ∨ ¬ v 253 ∨ ¬ v 34 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b253 : v 253 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b93 : v 93 := u2x1 h.g33.c4096 (neg2 b253)
  have b42 : ¬ v 42 := u9x0 (d14391 v h) (neg2 b45) (neg2 b93) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b58 : ¬ v 58 := u4x3 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b57)
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b173 : ¬ v 173 := u3x0 h.g27.c3589 (neg2 b93) b62
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b15 : v 15 := u6x0 (d14376 v h) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  have b69 : ¬ v 69 := u3x1 h.g33.c4098 (neg2 b253) b16
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b359 : ¬ v 359 := u7x0 (d14389 v h) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b230 : ¬ v 230 := u3x1 h.g53.c7251 (neg2 b360) b2
  have b225 : ¬ v 225 := u3x1 h.g53.c7250 (neg2 b360) b1
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b46 : ¬ v 46 := u4x2 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b48)
  have b9 : ¬ v 9 := u4x0 h.g1.c137 (neg2 b15) (neg2 b45) (neg2 b48)
  have b72 : v 72 := u5x4 h.g17.c2189 b42 b69 b46 (neg2 b87)
  have b88 : ¬ v 88 := u5x4 h.g17.c2190 b42 b69 b46 (neg2 b87)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b207 : ¬ v 207 := u3x0 h.g29.c3806 (neg2 b68) b9
  have b275 : v 275 := u4x2 (d13940 v h) b9 (neg2 b360) b274
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b300 : v 300 := u4x3 h.g48.c6760 (neg2 b93) b298 b299
  have b212 : ¬ v 212 := u3x1 h.g48.c6757 (neg2 b300) b62
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  have b91 : ¬ v 91 := u19x0 (d14392 v h) b318 b194 b175 (neg2 b48) b41 b67 (neg2 b156) b173 b230 b225 (neg2 b256) (neg2 b34) (neg2 b15) (neg2 b12) (neg2 b3) b122 (neg2 b4) (neg2 b68)
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b205 : v 205 := u4x1 h.g29.c3813 (neg2 b208) b206 b207
  have b10 : v 10 := u6x0 (d13766 v h) b206 b242 b136 (neg2 b72) b2
  have b37 : v 37 := u3x2 h.g29.c3794 (neg2 b205) (neg2 b82)
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d14394 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 45 ∨ ¬ v 253 ∨ ¬ v 34 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b253 : v 253 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b93 : v 93 := u2x1 h.g33.c4096 (neg2 b253)
  have b42 : ¬ v 42 := u9x0 (d14391 v h) (neg2 b45) (neg2 b93) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b359 : ¬ v 359 := u7x0 (d14389 v h) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b230 : ¬ v 230 := u3x1 h.g53.c7251 (neg2 b360) b2
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b15 : v 15 := u6x0 (d14376 v h) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b48 : ¬ v 48 := u10x0 (d14393 v h) b41 (neg2 b45) (neg2 b253) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b350 : ¬ v 350 := u3x0 h.g53.c7173 (neg2 b256) b48
  have b194 : v 194 := u5x3 h.g44.c6172 b16 b122 b48 b230
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  exact u3x3 h.g52.c7160 (neg2 b349) (neg2 b194) b42

theorem d14395 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 253 ∨ ¬ v 34 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : v 253 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b93 : v 93 := u2x1 h.g33.c4096 (neg2 b253)
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b58 : ¬ v 58 := u4x3 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b57)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b359 : ¬ v 359 := u7x0 (d14389 v h) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b15 : v 15 := u6x0 (d14376 v h) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b42 : ¬ v 42 := u9x0 (d14391 v h) (neg2 b45) (neg2 b93) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b41 : v 41 := u9x0 (d14394 v h) (neg2 b45) (neg2 b253) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b10 : ¬ v 10 := u4x1 h.g3.c284 (neg2 b3) (neg2 b41) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b61 : ¬ v 61 := u4x3 h.g8.c732 (neg2 b41) (neg2 b45) (neg2 b57)
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b48 : v 48 := u12x0 (d14390 v h) b46 b62 b58 (neg2 b93) (neg2 b360) b38 (neg2 b15) (neg2 b12) b2 (neg2 b4) (neg2 b11)
  have b64 : ¬ v 64 := u4x3 h.g8.c735 (neg2 b41) (neg2 b48) (neg2 b57)
  have b9 : ¬ v 9 := u4x0 h.g1.c137 (neg2 b15) (neg2 b45) (neg2 b48)
  have b71 : v 71 := u5x3 h.g21.c2892 b58 b61 b62 b64
  have b206 : v 206 := u7x1 (d13588 v h) b9 b242 b172 b241 b205 (neg2 b68)
  exact u3x3 h.g29.c3799 (neg2 b206) (neg2 b71) b10

theorem d14397 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 72 ∨ v 134 ∨ v 206 ∨ v 242 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b136 : v 136 := u6x3 (d13766 v h) b10 b206 b242 (neg2 b72) b2
  exact u4x4 h.g24.c3349 (neg2 b136) b133 b134 b135

theorem d14399 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 45 ∨ ¬ v 360 ∨ ¬ v 34 ∨ v 2 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b360 : v 360 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b230 : ¬ v 230 := u3x1 h.g53.c7251 (neg2 b360) b2
  have b225 : ¬ v 225 := u3x1 h.g53.c7250 (neg2 b360) b1
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b275 : v 275 := u4x2 (d13940 v h) b9 (neg2 b360) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b37 : v 37 := u5x1 h.g40.c5173 b9 b45 (neg2 b208) b225
  have b10 : v 10 := u5x0 h.g40.c5200 b122 b45 (neg2 b208) b230
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d14400 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 136 ∨ ¬ v 194 ∨ ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 158 ∨ ¬ v 4 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u4x2 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b22)
  have b21 : ¬ v 21 := u4x2 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b22)
  have b265 : ¬ v 265 := u3x0 h.g45.c6467 (neg2 b136) b21
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : ¬ v 267 := u3x0 h.g45.c6481 (neg2 b194) b18
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d14401 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ ¬ v 34 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b253 : v 253 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b359 : ¬ v 359 := u7x0 (d14389 v h) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b230 : ¬ v 230 := u3x1 h.g53.c7251 (neg2 b360) b2
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b15 : v 15 := u6x0 (d14376 v h) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b93 : v 93 := u2x1 h.g33.c4096 (neg2 b253)
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b58 : ¬ v 58 := u4x3 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b45 : ¬ v 45 := u8x0 (d14395 v h) (neg2 b253) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b9 : v 9 := u6x0 (d14399 v h) b45 (neg2 b360) (neg2 b34) b2 (neg2 b4)
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b194 : v 194 := u5x3 h.g40.c5197 b10 b122 b45 b230
  have b53 : v 53 := u5x3 h.g40.c5203 b10 b122 b45 b230
  have b300 : ¬ v 300 := u3x0 h.g48.c6754 (neg2 b194) b58
  have b54 : ¬ v 54 := u4x3 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b53)
  have b56 : ¬ v 56 := u4x3 h.g2.c165 (neg2 b9) (neg2 b15) (neg2 b53)
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  have b136 : v 136 := u2x1 h.g48.c6736 (neg2 b298)
  have b22 : ¬ v 22 := u8x0 (d14400 v h) (neg2 b136) (neg2 b194) (neg2 b9) (neg2 b12) (neg2 b158) (neg2 b4) (neg2 b11)
  have b48 : v 48 := u5x2 h.g44.c6178 b16 b122 b56 b230
  have b46 : v 46 := u5x2 h.g42.c5665 b22 b38 b54 b62
  exact u4x4 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46) (neg2 b48)

theorem d14402 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 9 ∨ ¬ v 34 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b15 : v 15 := u6x0 (d14376 v h) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b359 : ¬ v 359 := u7x0 (d14389 v h) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b253 : ¬ v 253 := u7x0 (d14401 v h) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b255 : v 255 := u4x3 h.g33.c4120 (neg2 b256) b253 b254
  have b71 : ¬ v 71 := u3x1 h.g33.c4114 (neg2 b255) b16
  have b230 : ¬ v 230 := u3x1 h.g53.c7251 (neg2 b360) b2
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b194 : v 194 := u5x3 h.g40.c5197 b10 b122 b45 b230
  have b53 : v 53 := u5x3 h.g40.c5203 b10 b122 b45 b230
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b56 : ¬ v 56 := u4x3 h.g2.c165 (neg2 b9) (neg2 b15) (neg2 b53)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b48 : v 48 := u5x2 h.g44.c6178 b16 b122 b56 b230
  have b91 : ¬ v 91 := u3x1 h.g33.c4119 (neg2 b255) b56
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b46 : ¬ v 46 := u4x2 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b48)
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  have b191 : v 191 := u5x2 h.g28.c3722 (neg2 b194) b190 b192 b193
  have b90 : v 90 := u2x1 h.g28.c3698 (neg2 b191)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  have b37 : ¬ v 37 := u4x1 h.g7.c654 (neg2 b34) (neg2 b50) (neg2 b53)
  have b114 : ¬ v 114 := u3x0 h.g23.c3207 (neg2 b90) b49
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b242 : ¬ v 242 := u3x0 h.g32.c4034 (neg2 b83) b37
  have b42 : ¬ v 42 := u4x2 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b48)
  have b72 : ¬ v 72 := u5x1 (d14378 v h) b10 b242 (neg2 b244) (neg2 b70)
  exact u5x5 h.g17.c2240 b42 b45 b46 b71 b72

theorem d14403 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 34 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b15 : v 15 := u6x0 (d14376 v h) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b359 : ¬ v 359 := u7x0 (d14389 v h) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b253 : ¬ v 253 := u7x0 (d14401 v h) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b255 : v 255 := u4x3 h.g33.c4120 (neg2 b256) b253 b254
  have b71 : ¬ v 71 := u3x1 h.g33.c4114 (neg2 b255) b16
  have b230 : ¬ v 230 := u3x1 h.g53.c7251 (neg2 b360) b2
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b45 : v 45 := u8x0 (d14402 v h) (neg2 b9) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b48 : ¬ v 48 := u4x3 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b45)
  have b194 : v 194 := u5x3 h.g44.c6172 b16 b122 b48 b230
  have b56 : v 56 := u5x3 h.g44.c6178 b16 b122 b48 b230
  have b87 : ¬ v 87 := u3x1 h.g33.c4118 (neg2 b255) b48
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b54 : ¬ v 54 := u4x2 h.g2.c167 (neg2 b11) (neg2 b15) (neg2 b56)
  have b53 : ¬ v 53 := u4x2 h.g2.c165 (neg2 b9) (neg2 b15) (neg2 b56)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : ¬ v 41 := u4x2 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b42)
  have b37 : ¬ v 37 := u4x1 h.g7.c626 (neg2 b34) (neg2 b42) (neg2 b45)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b40 : v 40 := u8x2 (d14386 v h) (neg2 b86) b41 (neg2 b45) b33 (neg2 b34) b2 b116
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b50 : ¬ v 50 := u4x2 h.g7.c657 (neg2 b34) (neg2 b40) (neg2 b56)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b72 : v 72 := u5x4 h.g19.c2565 b50 b53 b54 b71
  have b242 : ¬ v 242 := u3x0 h.g32.c4034 (neg2 b83) b37
  exact u5x5 (d14378 v h) b10 (neg2 b72) b242 (neg2 b244) (neg2 b70)

theorem d14404 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 67 ∨ ¬ v 91 ∨ ¬ v 48 ∨ v 189 ∨ v 194 ∨ v 230 ∨ v 225 ∨ ¬ v 34 ∨ ¬ v 15 ∨ ¬ v 12 ∨ ¬ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b42 : ¬ v 42 := u4x2 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b48)
  have b156 : ¬ v 156 := u16x5 (d14377 v h) (neg2 b91) (neg2 b40) b230 b225 b67 (neg2 b48) b194 b189 (neg2 b34) (neg2 b15) (neg2 b12) (neg2 b3) b122 (neg2 b4) (neg2 b68)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  exact u2x2 h.g25.c3466 (neg2 b155) b86

theorem d14405 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ ¬ v 48 ∨ v 189 ∨ v 194 ∨ ¬ v 45 ∨ v 9 ∨ ¬ v 95 ∨ v 230 ∨ v 225 ∨ ¬ v 34 ∨ ¬ v 15 ∨ ¬ v 12 ∨ ¬ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b206 : v 206 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b91 : v 91 := u2x1 h.g29.c3797 (neg2 b206)
  have b67 : ¬ v 67 := u3x1 h.g29.c3798 (neg2 b206) b9
  have b61 : v 61 := u3x2 h.g29.c3804 (neg2 b206) (neg2 b95)
  have b40 : ¬ v 40 := u15x0 (d14404 v h) b67 (neg2 b91) (neg2 b48) b189 b194 b230 b225 (neg2 b34) (neg2 b15) (neg2 b12) (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b58 : ¬ v 58 := u4x2 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b61)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3481 (neg2 b95) b58
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  exact u5x5 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158) b155

theorem d14406 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b15 : v 15 := u6x0 (d14376 v h) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b152 : ¬ v 152 := u3x0 h.g25.c3450 (neg2 b68) b1
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b359 : ¬ v 359 := u7x0 (d14389 v h) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b225 : ¬ v 225 := u3x1 h.g53.c7250 (neg2 b360) b1
  have b230 : ¬ v 230 := u3x1 h.g53.c7251 (neg2 b360) b2
  have b253 : ¬ v 253 := u7x0 (d14401 v h) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b255 : v 255 := u4x3 h.g33.c4120 (neg2 b256) b253 b254
  have b95 : v 95 := u2x1 h.g33.c4112 (neg2 b255)
  have b9 : ¬ v 9 := u7x0 (d14403 v h) (neg2 b34) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b207 : ¬ v 207 := u3x0 h.g29.c3806 (neg2 b68) b9
  have b275 : v 275 := u4x2 (d13940 v h) b9 (neg2 b360) b274
  have b45 : v 45 := u6x1 (d14399 v h) b9 (neg2 b360) (neg2 b34) b2 (neg2 b4)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b189 : ¬ v 189 := u3x1 h.g46.c6546 (neg2 b275) b1
  have b48 : v 48 := u5x2 h.g44.c6173 b16 b122 b194 (neg2 b256)
  have b206 : ¬ v 206 := u16x0 (d14405 v h) (neg2 b48) b189 b194 (neg2 b45) b9 (neg2 b95) b230 b225 (neg2 b34) (neg2 b15) (neg2 b12) (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b205 : v 205 := u4x1 h.g29.c3813 (neg2 b208) b206 b207
  have b90 : v 90 := u2x1 h.g29.c3789 (neg2 b205)
  have b10 : v 10 := u3x2 h.g29.c3791 (neg2 b205) (neg2 b70)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b153 : v 153 := u6x2 (d14356 v h) b9 (neg2 b10) b2 (neg2 b4) (neg2 b68)
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  have b83 : ¬ v 83 := u8x0 (d14372 v h) (neg2 b48) (neg2 b255) (neg2 b153) b33 (neg2 b34) b101 b152
  have b114 : ¬ v 114 := u3x0 h.g23.c3207 (neg2 b90) b49
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  exact u4x4 (d8545 v h) b1 (neg2 b68) b114 b115

theorem d14407 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 9 ∨ v 34 ∨ v 2 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b189 : ¬ v 189 := u3x1 h.g46.c6546 (neg2 b275) b1
  have b359 : ¬ v 359 := u3x0 h.g53.c7246 (neg2 b208) b9
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  exact u3x3 h.g53.c7250 (neg2 b360) (neg2 b225) b1

theorem d14408 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 34 ∨ v 2 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u5x0 (d14407 v h) b9 b34 b2 (neg2 b68)
  have b225 : ¬ v 225 := u4x1 (d8250 v h) b1 b275 b274
  have b360 : ¬ v 360 := u4x1 (d13940 v h) b9 b275 b274
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  exact u3x3 h.g53.c7242 (neg2 b359) (neg2 b189) b1

theorem d14409 (v : Nat → Prop) (h : Inputs v) : v 225 ∨ v 186 ∨ ¬ v 115 ∨ v 34 ∨ ¬ v 3 ∨ v 2 ∨ ¬ v 4 ∨ v 188 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : ¬ v 225 := fun z => rejected (Or.inl z)
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b185 : ¬ v 185 := u1x0 (d14334 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  have b187 : v 187 := u5x3 h.g28.c3689 (neg2 b189) b185 b186 b188
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  exact u2x2 h.g28.c3673 (neg2 b187) b91

theorem d14410 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b188 : ¬ v 188 := u3x0 h.g28.c3682 (neg2 b68) b1
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b15 : v 15 := u6x0 (d14376 v h) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  have b34 : ¬ v 34 := u6x0 (d14406 v h) (neg2 b12) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b155 : v 155 := u6x3 (d12579 v h) (neg2 b68) b34 b1 b2 b114
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : ¬ v 41 := u4x2 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b42)
  have b186 : ¬ v 186 := u3x0 h.g28.c3671 (neg2 b86) b41
  have b9 : v 9 := u4x0 (d14408 v h) b34 b2 (neg2 b68)
  have b225 : v 225 := u8x0 (d14409 v h) b186 (neg2 b115) b34 (neg2 b3) b2 (neg2 b4) b188
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b45 : v 45 := u7x0 (d8341 v h) b322 b350 b41 b66 (neg2 b208) b67
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  exact u4x4 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b45) (neg2 b48)

theorem d14411 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b12 : ¬ v 12 := u5x0 (d14410 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b188 : ¬ v 188 := u3x0 h.g28.c3682 (neg2 b68) b1
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b9 : v 9 := u4x0 (d14408 v h) b34 b2 (neg2 b68)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b155 : v 155 := u6x3 (d12579 v h) (neg2 b68) b34 b1 b2 b114
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : ¬ v 41 := u4x2 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b42)
  have b186 : ¬ v 186 := u3x0 h.g28.c3671 (neg2 b86) b41
  have b225 : v 225 := u8x0 (d14409 v h) b186 (neg2 b115) b34 (neg2 b3) b2 (neg2 b4) b188
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b45 : v 45 := u7x0 (d8341 v h) b322 b350 b41 b66 (neg2 b208) b67
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45) (neg2 b46)

theorem d14413 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 9 ∨ ¬ v 220 ∨ ¬ v 15 ∨ v 276 ∨ v 194 ∨ ¬ v 34 ∨ v 12 ∨ ¬ v 3 ∨ v 122 ∨ ¬ v 4 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b62 : ¬ v 62 := u4x3 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b61)
  have b64 : ¬ v 64 := u4x3 h.g2.c193 (neg2 b9) (neg2 b15) (neg2 b61)
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  have b16 : v 16 := u5x0 h.g44.c6177 b122 b48 (neg2 b220) b64
  have b10 : ¬ v 10 := u4x2 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b16)
  have b40 : ¬ v 40 := u4x3 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34)
  have b24 : v 24 := u5x0 h.g44.c6312 b40 b48 (neg2 b220) b64
  have b17 : ¬ v 17 := u4x2 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b24)
  have b18 : ¬ v 18 := u4x2 h.g2.c209 (neg2 b4) (neg2 b16) (neg2 b24)
  have b21 : ¬ v 21 := u4x2 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b24)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  exact u6x6 (d12257 v h) b265 b266 b276 b273 b10 b21

theorem d14415 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 64 ∨ ¬ v 9 ∨ ¬ v 220 ∨ ¬ v 15 ∨ v 276 ∨ ¬ v 34 ∨ ¬ v 3 ∨ v 122 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b16 : v 16 := u5x0 h.g44.c6177 b122 b48 (neg2 b220) b64
  have b10 : ¬ v 10 := u4x2 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b16)
  have b40 : ¬ v 40 := u4x3 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34)
  have b24 : v 24 := u5x0 h.g44.c6312 b40 b48 (neg2 b220) b64
  have b17 : ¬ v 17 := u4x2 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b24)
  have b18 : ¬ v 18 := u4x2 h.g2.c209 (neg2 b4) (neg2 b16) (neg2 b24)
  have b21 : ¬ v 21 := u4x2 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b24)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  exact u6x6 (d12257 v h) b265 b266 b276 b273 b10 b21

theorem d14416 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 61 ∨ ¬ v 9 ∨ ¬ v 220 ∨ ¬ v 15 ∨ ¬ v 208 ∨ ¬ v 34 ∨ ¬ v 3 ∨ v 122 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b10 : v 10 := u5x0 h.g40.c5202 b122 b45 (neg2 b208) b61
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b21 : v 21 := u5x0 h.g41.c5337 b37 b45 (neg2 b208) b61
  have b17 : ¬ v 17 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b21)
  have b18 : ¬ v 18 := u4x2 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b21)
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : ¬ v 267 := u3x0 h.g45.c6486 (neg2 b220) b24
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d14417 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 275 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b34 : v 34 := u5x0 (d14411 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b12 : ¬ v 12 := u5x0 (d14410 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b15 : v 15 := u4x1 (d14365 v h) (neg2 b225) b2 (neg2 b68)
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b220 : v 220 := u2x1 h.g53.c7241 (neg2 b359)
  have b9 : v 9 := u3x2 h.g53.c7246 (neg2 b359) (neg2 b208)
  have b61 : ¬ v 61 := u12x0 (d14413 v h) (neg2 b9) (neg2 b220) (neg2 b15) b276 b194 (neg2 b34) b12 (neg2 b3) b122 (neg2 b4) (neg2 b11)
  have b45 : v 45 := u10x0 (d14416 v h) b61 (neg2 b9) (neg2 b220) (neg2 b15) (neg2 b208) (neg2 b34) (neg2 b3) b122 (neg2 b4)
  have b48 : ¬ v 48 := u4x3 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45)
  have b64 : v 64 := u10x1 (d14415 v h) b48 (neg2 b9) (neg2 b220) (neg2 b15) b276 (neg2 b34) (neg2 b3) b122 (neg2 b4)
  have b62 : v 62 := u5x4 h.g41.c5524 b12 b122 b46 b194
  exact u4x4 h.g2.c195 (neg2 b11) (neg2 b15) (neg2 b62) (neg2 b64)

theorem d14418 (v : Nat → Prop) (h : Inputs v) : v 276 ∨ v 48 ∨ ¬ v 220 ∨ ¬ v 15 ∨ ¬ v 9 ∨ v 194 ∨ ¬ v 208 ∨ ¬ v 34 ∨ v 12 ∨ ¬ v 3 ∨ v 122 ∨ ¬ v 4 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : ¬ v 276 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b61 : ¬ v 61 := u12x0 (d14413 v h) (neg2 b9) (neg2 b220) (neg2 b15) b276 b194 (neg2 b34) b12 (neg2 b3) b122 (neg2 b4) (neg2 b11)
  have b64 : v 64 := u10x1 (d14415 v h) b48 (neg2 b9) (neg2 b220) (neg2 b15) b276 (neg2 b34) (neg2 b3) b122 (neg2 b4)
  have b45 : v 45 := u10x0 (d14416 v h) b61 (neg2 b9) (neg2 b220) (neg2 b15) (neg2 b208) (neg2 b34) (neg2 b3) b122 (neg2 b4)
  have b62 : ¬ v 62 := u4x2 h.g2.c195 (neg2 b11) (neg2 b15) (neg2 b64)
  have b46 : ¬ v 46 := u4x3 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45)
  exact u5x5 h.g41.c5524 b12 b122 b46 b194 b62

theorem d14419 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 220 ∨ ¬ v 15 ∨ ¬ v 9 ∨ ¬ v 275 ∨ ¬ v 34 ∨ v 12 ∨ ¬ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b276 : v 276 := u13x0 (d14418 v h) b48 (neg2 b220) (neg2 b15) (neg2 b9) b194 (neg2 b208) (neg2 b34) b12 (neg2 b3) b122 (neg2 b4) (neg2 b11)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b16 : v 16 := u5x0 h.g44.c6175 b122 b48 (neg2 b220) b230
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b10 : ¬ v 10 := u4x2 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b16)
  exact u5x5 h.g40.c5201 b10 b122 b45 (neg2 b208) (neg2 b244)

theorem d14420 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 15 ∨ ¬ v 9 ∨ ¬ v 275 ∨ ¬ v 34 ∨ v 12 ∨ ¬ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b48 : v 48 := u11x0 (d14419 v h) (neg2 b220) (neg2 b15) (neg2 b9) (neg2 b275) (neg2 b34) b12 (neg2 b3) b2 (neg2 b4) (neg2 b11)
  have b46 : ¬ v 46 := u4x2 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b48)
  have b45 : ¬ v 45 := u4x2 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b48)
  have b62 : v 62 := u5x4 h.g41.c5524 b12 b122 b46 b194
  have b61 : v 61 := u10x1 (d14416 v h) b45 (neg2 b9) (neg2 b220) (neg2 b15) (neg2 b208) (neg2 b34) (neg2 b3) b122 (neg2 b4)
  exact u4x4 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b61) (neg2 b62)

theorem d14421 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 9 ∨ ¬ v 275 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b34 : v 34 := u5x0 (d14411 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b12 : ¬ v 12 := u5x0 (d14410 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b220 : ¬ v 220 := u10x0 (d14420 v h) (neg2 b15) (neg2 b9) (neg2 b275) (neg2 b34) b12 (neg2 b3) b2 (neg2 b4) (neg2 b11)
  have b359 : ¬ v 359 := u2x0 h.g53.c7241 b220
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b230 : ¬ v 230 := u3x1 h.g53.c7251 (neg2 b360) b2
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  have b10 : v 10 := u5x0 h.g40.c5197 b122 b45 b194 b230
  have b16 : v 16 := u5x0 h.g44.c6173 b122 b48 b194 (neg2 b256)
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d14422 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 275 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b225 : ¬ v 225 := u6x0 (d14417 v h) (neg2 b275) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b189 : ¬ v 189 := u3x1 h.g46.c6546 (neg2 b275) b1
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b34 : v 34 := u5x0 (d14411 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b12 : ¬ v 12 := u5x0 (d14410 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b15 : ¬ v 15 := u7x0 (d14421 v h) (neg2 b9) (neg2 b275) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b16 : ¬ v 16 := u6x0 (d14369 v h) b15 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b153 : ¬ v 153 := u6x0 (d14373 v h) b15 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b359 : ¬ v 359 := u2x0 h.g53.c7241 b220
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b255 : v 255 := u4x3 h.g33.c4120 (neg2 b256) b253 b254
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b48 : v 48 := u5x2 h.g44.c6173 b16 b122 b194 (neg2 b256)
  have b95 : v 95 := u2x1 h.g33.c4112 (neg2 b255)
  have b230 : ¬ v 230 := u3x1 h.g53.c7251 (neg2 b360) b2
  have b42 : ¬ v 42 := u4x2 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b48)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b10 : v 10 := u5x0 h.g40.c5197 b122 b45 b194 b230
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b64 : ¬ v 64 := u4x3 h.g8.c685 (neg2 b34) (neg2 b40) (neg2 b58)
  exact u5x5 h.g20.c2793 b57 b61 b66 b67 b64

theorem d14423 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 45 ∨ ¬ v 256 ∨ v 9 ∨ v 225 ∨ v 189 ∨ v 194 ∨ ¬ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b16 : ¬ v 16 := u6x0 (d14369 v h) b15 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b153 : ¬ v 153 := u6x0 (d14373 v h) b15 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b48 : v 48 := u5x2 h.g44.c6173 b16 b122 b194 (neg2 b256)
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  exact u4x4 h.g7.c641 (neg2 b37) (neg2 b40) (neg2 b45) (neg2 b48)

theorem d14424 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 16 ∨ v 9 ∨ v 225 ∨ v 189 ∨ ¬ v 208 ∨ ¬ v 34 ∨ ¬ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b359 : ¬ v 359 := u3x0 h.g53.c7246 (neg2 b208) b9
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b45 : v 45 := u6x1 (d14399 v h) b9 (neg2 b360) (neg2 b34) b2 (neg2 b4)
  have b207 : ¬ v 207 := u3x0 h.g29.c3806 (neg2 b68) b9
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b10 : ¬ v 10 := u6x1 (d14356 v h) b9 b153 b2 (neg2 b4) (neg2 b68)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b206 : v 206 := u4x2 h.g29.c3813 (neg2 b208) b205 b207
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b91 : v 91 := u2x1 h.g29.c3797 (neg2 b206)
  have b67 : ¬ v 67 := u3x1 h.g29.c3798 (neg2 b206) b9
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b56 : ¬ v 56 := u4x3 h.g3.c321 (neg2 b4) (neg2 b16) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50)
  exact u5x5 h.g19.c2468 b49 b53 b66 b67 b56

theorem d14425 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 153 ∨ ¬ v 45 ∨ v 207 ∨ ¬ v 208 ∨ ¬ v 34 ∨ ¬ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b10 : ¬ v 10 := u4x1 h.g3.c262 (neg2 b4) (neg2 b34) (neg2 b37)
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b206 : v 206 := u4x2 h.g29.c3813 (neg2 b208) b205 b207
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b91 : v 91 := u2x1 h.g29.c3797 (neg2 b206)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b49 : v 49 := u5x0 (d14370 v h) (neg2 b91) (neg2 b153) b33 (neg2 b68)
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  exact u4x4 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b49) (neg2 b50)

theorem d14426 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b34 : v 34 := u5x0 (d14411 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u5x0 (d14410 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b189 : ¬ v 189 := u3x1 h.g46.c6546 (neg2 b275) b1
  have b225 : ¬ v 225 := u6x0 (d14417 v h) (neg2 b275) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b9 : ¬ v 9 := u6x0 (d14422 v h) (neg2 b275) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b207 : ¬ v 207 := u3x0 h.g29.c3806 (neg2 b68) b9
  have b359 : ¬ v 359 := u3x0 h.g53.c7246 (neg2 b208) b9
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b230 : ¬ v 230 := u3x1 h.g53.c7251 (neg2 b360) b2
  have b45 : v 45 := u6x1 (d14399 v h) b9 (neg2 b360) (neg2 b34) b2 (neg2 b4)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b15 : v 15 := u11x0 (d14423 v h) (neg2 b45) (neg2 b256) b9 b225 b189 b194 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  have b16 : v 16 := u5x0 h.g44.c6173 b122 b48 b194 (neg2 b256)
  have b40 : ¬ v 40 := u4x3 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34)
  have b319 : ¬ v 319 := u3x0 h.g50.c6916 (neg2 b256) b40
  have b153 : v 153 := u11x0 (d14424 v h) (neg2 b16) b9 b225 b189 (neg2 b208) (neg2 b34) (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b37 : ¬ v 37 := u10x0 (d14425 v h) (neg2 b153) (neg2 b45) b207 (neg2 b208) (neg2 b34) (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b318 : ¬ v 318 := u3x0 h.g49.c6906 (neg2 b208) b37
  have b67 : v 67 := u5x3 h.g15.c1818 b33 b37 b66 b40
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b114 : v 114 := u4x2 (d7748 v h) b1 b116 (neg2 b67)
  exact u2x2 h.g23.c3201 (neg2 b114) b82

theorem d14427 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 318 ∨ v 40 ∨ ¬ v 244 ∨ v 33 ∨ v 317 ∨ v 66 ∨ v 116 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b67 : v 67 := u5x3 h.g15.c1818 b33 b37 b66 b40
  have b319 : ¬ v 319 := u3x0 h.g50.c6914 (neg2 b244) b37
  have b114 : v 114 := u4x2 (d7748 v h) b1 b116 (neg2 b67)
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  exact u2x2 h.g23.c3201 (neg2 b114) b82

theorem d14428 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 45 ∨ ¬ v 220 ∨ v 9 ∨ ¬ v 244 ∨ ¬ v 34 ∨ v 317 ∨ ¬ v 3 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b40 : ¬ v 40 := u4x3 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34)
  have b318 : ¬ v 318 := u3x0 h.g49.c6908 (neg2 b220) b40
  have b37 : v 37 := u8x0 (d14427 v h) b318 b40 (neg2 b244) b33 b317 b66 b116
  have b10 : ¬ v 10 := u4x1 h.g3.c262 (neg2 b4) (neg2 b34) (neg2 b37)
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b95 : v 95 := u2x1 h.g32.c4029 (neg2 b242)
  have b67 : ¬ v 67 := u3x1 h.g32.c4030 (neg2 b242) b9
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b64 : ¬ v 64 := u4x3 h.g4.c349 (neg2 b4) (neg2 b16) (neg2 b58)
  exact u5x5 h.g20.c2793 b57 b61 b66 b67 b64

theorem d14429 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 9 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b12 : ¬ v 12 := u5x0 (d14410 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u5x0 (d14426 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b360 : ¬ v 360 := u4x1 (d13940 v h) b9 b275 b274
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b194 : ¬ v 194 := u3x1 h.g53.c7243 (neg2 b359) b2
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b189 : ¬ v 189 := u3x1 h.g53.c7242 (neg2 b359) b1
  have b220 : v 220 := u2x1 h.g53.c7241 (neg2 b359)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b225 : ¬ v 225 := u4x1 (d8250 v h) b1 b275 b274
  have b34 : v 34 := u5x0 (d14411 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b16 : ¬ v 16 := u11x0 (d14428 v h) (neg2 b45) (neg2 b220) b9 (neg2 b244) (neg2 b34) b317 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b48 : v 48 := u5x2 h.g44.c6175 b16 b122 (neg2 b220) b230
  have b15 : ¬ v 15 := u4x1 h.g1.c139 (neg2 b11) (neg2 b46) (neg2 b48)
  have b153 : ¬ v 153 := u6x0 (d14373 v h) b15 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  exact u4x4 h.g7.c641 (neg2 b37) (neg2 b40) (neg2 b45) (neg2 b48)

theorem d14430 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u5x0 (d14426 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b225 : ¬ v 225 := u4x1 (d8250 v h) b1 b275 b274
  have b34 : v 34 := u5x0 (d14411 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b360 : ¬ v 360 := u4x1 (d13940 v h) b9 b275 b274
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b189 : ¬ v 189 := u3x1 h.g53.c7242 (neg2 b359) b1
  have b194 : ¬ v 194 := u3x1 h.g53.c7243 (neg2 b359) b2
  have b45 : ¬ v 45 := u6x0 (d14429 v h) b9 b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b37 : v 37 := u5x1 h.g40.c5170 b9 b45 b189 b225
  have b10 : v 10 := u5x0 h.g40.c5197 b122 b45 b194 b230
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d14431 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 37 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b34 : v 34 := u5x0 (d14411 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b10 : ¬ v 10 := u4x1 h.g3.c262 (neg2 b4) (neg2 b34) (neg2 b37)
  have b9 : v 9 := u5x0 (d14430 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u5x0 (d14426 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b12 : ¬ v 12 := u5x0 (d14410 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b194 : v 194 := u5x3 h.g40.c5197 b10 b122 b45 b230
  have b53 : v 53 := u5x3 h.g40.c5204 b10 b122 b45 (neg2 b244)
  have b359 : ¬ v 359 := u3x0 h.g53.c7243 (neg2 b194) b2
  have b54 : ¬ v 54 := u4x3 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b53)
  have b50 : ¬ v 50 := u4x2 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b53)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b46 : v 46 := u5x2 h.g41.c5528 b12 b122 b54 b230
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b191 : ¬ v 191 := u2x0 h.g28.c3698 b90
  have b15 : v 15 := u3x2 h.g46.c6560 (neg2 b276) (neg2 b256)
  have b192 : v 192 := u5x3 h.g28.c3722 (neg2 b194) b190 b191 b193
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  have b91 : v 91 := u2x1 h.g28.c3706 (neg2 b192)
  have b67 : ¬ v 67 := u3x1 h.g28.c3707 (neg2 b192) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3480 (neg2 b91) b50
  have b41 : v 41 := u5x0 h.g17.c2143 b45 b66 b67 b48
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b42 : ¬ v 42 := u4x3 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  exact u3x3 (d12721 v h) b42 b101 (neg2 b86)

theorem d14432 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b9 : v 9 := u5x0 (d14430 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u5x0 (d14426 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b34 : v 34 := u5x0 (d14411 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u5x0 (d14410 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b10 : ¬ v 10 := u4x1 h.g3.c262 (neg2 b4) (neg2 b34) (neg2 b37)
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b45 : v 45 := u6x0 (d14431 v h) (neg2 b37) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b46 : ¬ v 46 := u4x3 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b194 : v 194 := u5x3 h.g41.c5522 b12 b122 b46 b230
  have b212 : ¬ v 212 := u5x3 h.g41.c5525 b12 b122 b46 b230
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b349 : ¬ v 349 := u3x0 h.g52.c7160 (neg2 b194) b42
  have b359 : ¬ v 359 := u3x0 h.g53.c7243 (neg2 b194) b2
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b140 : v 140 := u2x1 h.g48.c6794 (neg2 b305)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b15 : v 15 := u3x2 h.g46.c6560 (neg2 b276) (neg2 b256)
  have b348 : ¬ v 348 := u3x0 h.g52.c7156 (neg2 b140) b46
  have b48 : ¬ v 48 := u4x3 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b45)
  have b350 : v 350 := u4x3 h.g53.c7174 (neg2 b87) b348 b349
  exact u3x3 h.g53.c7173 (neg2 b350) (neg2 b256) b48

theorem d14433 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b37 : ¬ v 37 := u5x0 (d14432 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b9 : v 9 := u5x0 (d14430 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u5x0 (d14426 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b34 : v 34 := u5x0 (d14411 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u5x0 (d14410 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b46 : ¬ v 46 := u4x3 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45)
  have b194 : v 194 := u5x3 h.g41.c5522 b12 b122 b46 b230
  have b212 : ¬ v 212 := u5x3 h.g41.c5525 b12 b122 b46 b230
  have b54 : v 54 := u5x3 h.g41.c5528 b12 b122 b46 b230
  have b359 : ¬ v 359 := u3x0 h.g53.c7243 (neg2 b194) b2
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b40 : v 40 := u8x2 (d14427 v h) b37 b318 (neg2 b244) b33 b317 b66 b116
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b16 : ¬ v 16 := u4x1 h.g3.c265 (neg2 b4) (neg2 b34) (neg2 b40)
  have b15 : v 15 := u3x2 h.g46.c6560 (neg2 b276) (neg2 b256)
  have b48 : ¬ v 48 := u4x3 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b45)
  have b56 : ¬ v 56 := u4x3 h.g2.c167 (neg2 b11) (neg2 b15) (neg2 b54)
  exact u5x5 h.g44.c6179 b16 b122 b48 b56 (neg2 b256)

theorem d14436 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 194 ∨ v 45 ∨ v 37 ∨ v 230 ∨ ¬ v 244 ∨ ¬ v 3 ∨ v 122 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b10 : v 10 := u5x0 h.g40.c5203 b122 b45 b53 b230
  have b21 : v 21 := u5x0 h.g41.c5339 b37 b45 b53 (neg2 b244)
  have b17 : ¬ v 17 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b21)
  have b18 : ¬ v 18 := u4x2 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b21)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : ¬ v 267 := u3x0 h.g45.c6481 (neg2 b194) b18
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d14437 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 56 ∨ ¬ v 194 ∨ ¬ v 256 ∨ v 230 ∨ ¬ v 34 ∨ ¬ v 3 ∨ v 122 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b16 : v 16 := u5x0 h.g44.c6178 b122 b48 b56 b230
  have b40 : ¬ v 40 := u4x3 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34)
  have b24 : v 24 := u5x0 h.g44.c6314 b40 b48 b56 (neg2 b256)
  have b17 : ¬ v 17 := u4x2 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b24)
  have b18 : ¬ v 18 := u4x2 h.g2.c209 (neg2 b4) (neg2 b16) (neg2 b24)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : ¬ v 267 := u3x0 h.g45.c6481 (neg2 b194) b18
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d14438 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 15 ∨ ¬ v 256 ∨ v 45 ∨ v 37 ∨ ¬ v 9 ∨ v 230 ∨ ¬ v 244 ∨ ¬ v 34 ∨ v 12 ∨ ¬ v 3 ∨ v 122 ∨ ¬ v 4 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b53 : v 53 := u9x0 (d14436 v h) (neg2 b194) b45 b37 b230 (neg2 b244) (neg2 b3) b122 (neg2 b4)
  have b56 : ¬ v 56 := u4x3 h.g2.c165 (neg2 b9) (neg2 b15) (neg2 b53)
  have b48 : v 48 := u9x0 (d14437 v h) b56 (neg2 b194) (neg2 b256) b230 (neg2 b34) (neg2 b3) b122 (neg2 b4)
  have b54 : ¬ v 54 := u4x3 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b53)
  have b46 : ¬ v 46 := u4x2 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b48)
  exact u5x5 h.g41.c5528 b12 b122 b46 b54 b230

theorem d14439 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 256 ∨ ¬ v 11 ∨ v 45 ∨ v 37 ∨ ¬ v 9 ∨ v 230 ∨ ¬ v 244 ∨ ¬ v 34 ∨ v 12 ∨ ¬ v 3 ∨ v 122 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b194 : ¬ v 194 := u14x0 (d14438 v h) (neg2 b15) (neg2 b256) b45 b37 (neg2 b9) b230 (neg2 b244) (neg2 b34) b12 (neg2 b3) b122 (neg2 b4) (neg2 b11)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b10 : v 10 := u5x0 h.g40.c5197 b122 b45 b194 b230
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  exact u5x5 h.g44.c6173 b16 b122 b48 b194 (neg2 b256)

theorem d14440 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 45 ∨ v 37 ∨ ¬ v 9 ∨ v 230 ∨ ¬ v 276 ∨ ¬ v 34 ∨ v 12 ∨ ¬ v 3 ∨ v 122 ∨ ¬ v 4 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b15 : v 15 := u3x2 h.g46.c6560 (neg2 b276) (neg2 b256)
  exact u13x13 (d14439 v h) (neg2 b15) (neg2 b256) (neg2 b11) b45 b37 (neg2 b9) b230 (neg2 b244) (neg2 b34) b12 (neg2 b3) b122 (neg2 b4)

theorem d14441 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 10 ∨ ¬ v 46 ∨ v 194 ∨ ¬ v 9 ∨ v 230 ∨ v 122 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d14442 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b3 : v 3 := u5x0 (d14363 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b12 : ¬ v 12 := u5x0 (d14410 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b34 : v 34 := u5x0 (d14411 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b275 : ¬ v 275 := u5x0 (d14426 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b225 : ¬ v 225 := u4x1 (d8250 v h) b1 b275 b274
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b9 : v 9 := u5x0 (d14430 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b37 : ¬ v 37 := u5x0 (d14432 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b45 : ¬ v 45 := u5x0 (d14433 v h) b2 (neg2 b4) (neg2 b68) (neg2 b11)
  have b256 : ¬ v 256 := u12x0 (d14440 v h) b45 b37 (neg2 b9) b230 (neg2 b276) (neg2 b34) b12 (neg2 b3) b122 (neg2 b4) (neg2 b11)
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b220 : v 220 := u2x1 h.g53.c7241 (neg2 b359)
  have b189 : ¬ v 189 := u3x1 h.g53.c7242 (neg2 b359) b1
  have b194 : ¬ v 194 := u3x1 h.g53.c7243 (neg2 b359) b2
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b10 : v 10 := u5x0 h.g40.c5197 b122 b45 b194 b230
  have b15 : ¬ v 15 := u8x0 (d14441 v h) (neg2 b10) (neg2 b46) b194 (neg2 b9) b230 b122 (neg2 b11)
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b16 : ¬ v 16 := u6x0 (d14369 v h) b15 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b153 : ¬ v 153 := u6x0 (d14373 v h) b15 (neg2 b3) b2 (neg2 b4) (neg2 b68)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  have b42 : ¬ v 42 := u4x2 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b48)
  have b91 : v 91 := u2x1 h.g30.c3880 (neg2 b219)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50)
  have b56 : ¬ v 56 := u4x3 h.g7.c657 (neg2 b34) (neg2 b40) (neg2 b50)
  exact u5x5 h.g19.c2468 b49 b53 b66 b67 b56

theorem d14517 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 69 ∨ v 176 ∨ ¬ v 71 ∨ v 46 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b137 : ¬ v 137 := u3x0 h.g24.c3352 (neg2 b69) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b138 : ¬ v 138 := u3x0 h.g24.c3360 (neg2 b71) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b139 : ¬ v 139 := u3x0 h.g24.c3371 (neg2 b88) b46
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d14521 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 4 ∨ v 12 ∨ ¬ v 11 ∨ ¬ v 157 ∨ ¬ v 71 ∨ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b122 : v 122 := u5x1 h.g41.c5522 b12 b46 b194 b230
  have b38 : v 38 := u5x1 h.g42.c5576 b12 b46 b194 b230
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  exact u4x4 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34) (neg2 b38)

theorem d14522 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 176 ∨ v 12 ∨ v 247 ∨ v 139 ∨ v 211 ∨ v 22 ∨ ¬ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b138 : ¬ v 138 := u3x0 h.g24.c3360 (neg2 b71) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b137 : ¬ v 137 := u3x0 h.g24.c3353 (neg2 b73) b22
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d14529 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 176 ∨ v 22 ∨ ¬ v 13 ∨ ¬ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u4x3 (d11657 v h) (neg2 b176) b22 b12
  have b265 : v 265 := u4x2 (d11793 v h) (neg2 b176) b22 b12
  have b5 : ¬ v 5 := u4x0 h.g0.c17 (neg2 b13) (neg2 b6) (neg2 b14)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  exact u2x2 (d8048 v h) (neg2 b127) b5

theorem d14547 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 266 ∨ v 11 ∨ v 5 ∨ ¬ v 12 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d12744 v h) (neg2 b266) b261 (neg2 b18) (neg2 b158)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b189 : ¬ v 189 := u3x1 h.g46.c6546 (neg2 b275) b1
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b38 : v 38 := u5x1 h.g41.c5478 b11 b153 b189 (neg2 b248)
  have b35 : v 35 := u5x1 h.g36.c4673 b5 (neg2 b163) b189 b225
  exact u4x4 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35) (neg2 b38)

theorem d14548 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 11 ∨ v 5 ∨ ¬ v 12 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b306 : ¬ v 306 := u5x0 (d12744 v h) (neg2 b266) b261 (neg2 b18) (neg2 b158)
  have b275 : ¬ v 275 := u6x0 (d14547 v h) (neg2 b266) b11 b5 (neg2 b12) b3
  have b225 : ¬ v 225 := u4x1 (d8250 v h) b1 b275 b274
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b38 : v 38 := u5x1 h.g41.c5480 b11 b153 (neg2 b212) b225
  have b35 : v 35 := u5x1 h.g36.c4673 b5 (neg2 b163) b189 b225
  exact u4x4 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35) (neg2 b38)

theorem d14549 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 38 ∨ ¬ v 199 ∨ v 5 ∨ ¬ v 12 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b35 : v 35 := u5x3 (d8291 v h) (neg2 b199) b1 (neg2 b163) b5
  exact u4x4 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35) (neg2 b38)

theorem d14550 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 38 ∨ v 11 ∨ v 5 ∨ ¬ v 12 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u5x0 (d14548 v h) b11 b5 (neg2 b12) b3
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b35 : ¬ v 35 := u4x2 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b38)
  have b19 : ¬ v 19 := u4x2 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b22)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b176 : ¬ v 176 := u3x1 h.g46.c6542 (neg2 b274) b11
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b37 : ¬ v 37 := u4x2 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b38)
  have b21 : ¬ v 21 := u4x2 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b22)
  have b373 : ¬ v 373 := u3x0 h.g55.c7362 (neg2 b172) b37
  have b345 : ¬ v 345 := u3x0 h.g52.c7130 (neg2 b172) b37
  have b338 : ¬ v 338 := u3x0 h.g51.c7072 (neg2 b172) b21
  have b366 : ¬ v 366 := u3x0 h.g54.c7304 (neg2 b172) b21
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b17 : v 17 := u9x7 (d9310 v h) (neg2 b225) b311 b367 b339 b310 b366 b338 b5
  exact u4x4 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33) (neg2 b38)

theorem d14551 (v : Nat → Prop) (h : Inputs v) : v 306 ∨ ¬ v 22 ∨ ¬ v 38 ∨ v 11 ∨ v 5 ∨ ¬ v 12 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b306 : ¬ v 306 := fun z => rejected (Or.inl z)
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u7x0 (d14550 v h) (neg2 b22) (neg2 b38) b11 b5 (neg2 b12) b3
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u5x0 (d14548 v h) b11 b5 (neg2 b12) b3
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u6x0 (d14549 v h) (neg2 b38) (neg2 b199) b5 (neg2 b12) b261
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b235 : ¬ v 235 := u5x4 (d9801 v h) b6 b306 b3 (neg2 b199)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b276 : ¬ v 276 := u5x1 (d10312 v h) b11 b307 b306 (neg2 b70)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b198 : v 198 := u7x2 (d11410 v h) b6 (neg2 b70) b19 b195 (neg2 b199) b105
  have b37 : ¬ v 37 := u4x2 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b38)
  have b21 : ¬ v 21 := u4x2 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b22)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b53 : v 53 := u5x3 h.g40.c5275 b21 b127 (neg2 b172) b235
  have b13 : v 13 := u4x3 (d7895 v h) b76 b11 b5
  have b54 : ¬ v 54 := u4x3 h.g4.c331 (neg2 b10) (neg2 b12) (neg2 b53)
  have b50 : v 50 := u5x0 h.g19.c2512 b69 b54 b71 (neg2 b92)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b4 : ¬ v 4 := u4x0 h.g3.c318 (neg2 b10) (neg2 b50) (neg2 b53)
  have b9 : ¬ v 9 := u4x1 h.g1.c150 (neg2 b2) (neg2 b50) (neg2 b53)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b189 : v 189 := u5x3 h.g39.c5152 b9 b37 b153 b225
  have b14 : ¬ v 14 := u4x1 h.g2.c222 (neg2 b12) (neg2 b22) (neg2 b23)
  have b39 : ¬ v 39 := u4x3 h.g5.c418 (neg2 b22) (neg2 b23) (neg2 b38)
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b47 : v 47 := u5x2 h.g43.c5907 b14 b39 b55 b230
  exact u4x4 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41) (neg2 b47)

theorem d14552 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 38 ∨ v 11 ∨ v 5 ∨ ¬ v 12 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u5x0 (d14548 v h) b11 b5 (neg2 b12) b3
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b163 : ¬ v 163 := u6x0 (d14549 v h) (neg2 b38) (neg2 b199) b5 (neg2 b12) b261
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b6 : ¬ v 6 := u7x0 (d14550 v h) (neg2 b22) (neg2 b38) b11 b5 (neg2 b12) b3
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b306 : v 306 := u7x0 (d14551 v h) (neg2 b22) (neg2 b38) b11 b5 (neg2 b12) b3
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b274 : ¬ v 274 := u3x0 h.g46.c6542 (neg2 b176) b11
  have b18 : ¬ v 18 := u4x2 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b22)
  have b225 : ¬ v 225 := u4x1 (d8250 v h) b1 b275 b274
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b198 : v 198 := u7x2 (d11410 v h) b6 (neg2 b70) b19 b195 (neg2 b199) b105
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  have b37 : ¬ v 37 := u4x2 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b38)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b53 : ¬ v 53 := u4x3 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50)
  exact u5x5 h.g40.c5159 b9 b37 b153 b53 (neg2 b244)

theorem d14553 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 225 ∨ ¬ v 10 ∨ v 11 ∨ v 307 ∨ v 163 ∨ ¬ v 38 ∨ v 5 ∨ ¬ v 12 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b37 : ¬ v 37 := u4x2 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b38)
  have b22 : ¬ v 22 := u6x0 (d14552 v h) (neg2 b38) b11 b5 (neg2 b12) b3
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b306 : v 306 := u5x3 (d10312 v h) b11 (neg2 b276) b307 (neg2 b70)
  have b54 : v 54 := u5x3 h.g42.c5591 b22 b127 b163 b235
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b53 : ¬ v 53 := u4x2 h.g4.c331 (neg2 b10) (neg2 b12) (neg2 b54)
  have b50 : ¬ v 50 := u4x2 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b54)
  have b34 : ¬ v 34 := u4x2 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b38)
  have b9 : v 9 := u5x0 h.g40.c5158 b37 b153 b53 b225
  have b2 : v 2 := u5x0 h.g35.c4435 b34 (neg2 b158) b50 b225
  exact u4x4 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4) (neg2 b10)

theorem d14554 (v : Nat → Prop) (h : Inputs v) : v 225 ∨ v 212 ∨ v 11 ∨ ¬ v 35 ∨ v 6 ∨ ¬ v 199 ∨ ¬ v 38 ∨ v 5 ∨ ¬ v 12 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : ¬ v 225 := fun z => rejected (Or.inl z)
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b22 : ¬ v 22 := u6x0 (d14552 v h) (neg2 b38) b11 b5 (neg2 b12) b3
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b37 : ¬ v 37 := u4x2 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b38)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u6x0 (d14549 v h) (neg2 b38) (neg2 b199) b5 (neg2 b12) b261
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b276 : ¬ v 276 := u10x0 (d14553 v h) b225 (neg2 b10) b11 b307 b163 (neg2 b38) b5 (neg2 b12) b3
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b176 : ¬ v 176 := u3x1 h.g46.c6542 (neg2 b274) b11
  have b306 : ¬ v 306 := u4x0 (d12751 v h) (neg2 b274) b261 (neg2 b2)
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b235 : ¬ v 235 := u5x4 (d9801 v h) b6 b306 b3 (neg2 b199)
  have b54 : v 54 := u5x3 h.g42.c5592 b22 b127 b163 (neg2 b248)
  have b53 : ¬ v 53 := u4x2 h.g4.c331 (neg2 b10) (neg2 b12) (neg2 b54)
  have b51 : ¬ v 51 := u4x2 h.g7.c660 (neg2 b35) (neg2 b38) (neg2 b54)
  have b9 : v 9 := u5x0 h.g40.c5158 b37 b153 b53 b225
  have b21 : v 21 := u5x0 h.g40.c5266 b127 b163 b53 b235
  have b198 : v 198 := u6x2 (d8516 v h) (neg2 b70) b6 b51 (neg2 b199) b5
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  exact u5x5 h.g12.c1376 b18 b69 b22 (neg2 b75) b72

theorem d14555 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 307 ∨ v 275 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  exact u4x4 (d12751 v h) (neg2 b306) (neg2 b274) b261 (neg2 b2)

theorem d14556 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 6 ∨ ¬ v 38 ∨ v 5 ∨ ¬ v 12 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b225 : ¬ v 225 := u4x0 (d14555 v h) b307 b275 b3
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b22 : ¬ v 22 := u6x0 (d14552 v h) (neg2 b38) b11 b5 (neg2 b12) b3
  have b212 : v 212 := u10x1 (d14554 v h) b225 b11 (neg2 b35) b6 (neg2 b199) (neg2 b38) b5 (neg2 b12) b3
  exact u3x3 h.g45.c6484 (neg2 b267) (neg2 b212) b22

theorem d14557 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 6 ∨ ¬ v 38 ∨ v 5 ∨ ¬ v 12 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b11 : v 11 := u6x0 (d14556 v h) b6 (neg2 b38) b5 (neg2 b12) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b225 : ¬ v 225 := u4x0 (d14555 v h) b307 b275 b3
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  have b198 : v 198 := u7x2 (d11410 v h) b6 (neg2 b70) b19 b195 (neg2 b199) b105
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b9 : ¬ v 9 := u4x0 h.g0.c23 (neg2 b11) (neg2 b10) (neg2 b12)
  have b37 : ¬ v 37 := u4x2 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b38)
  have b189 : v 189 := u5x3 h.g39.c5152 b9 b37 b153 b225
  have b53 : v 53 := u5x3 h.g40.c5158 b9 b37 b153 b225
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b54 : ¬ v 54 := u4x3 h.g4.c331 (neg2 b10) (neg2 b12) (neg2 b53)
  have b33 : ¬ v 33 := u4x2 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b38)
  have b50 : v 50 := u5x0 h.g19.c2512 b69 b54 b71 (neg2 b92)
  have b66 : v 66 := u5x2 h.g15.c1816 b33 b37 b67 b68
  have b4 : ¬ v 4 := u4x0 h.g3.c318 (neg2 b10) (neg2 b50) (neg2 b53)
  have b2 : v 2 := u2x0 (d12930 v h) (neg2 b66)
  have b13 : v 13 := u4x2 (d7886 v h) b76 (neg2 b66) b5
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b23 : ¬ v 23 := u4x3 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b22)
  have b235 : ¬ v 235 := u5x4 (d9801 v h) b6 b306 b3 (neg2 b199)
  exact u5x5 h.g43.c5916 b23 b127 b163 b55 b235

theorem d14558 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 6 ∨ ¬ v 38 ∨ v 5 ∨ ¬ v 12 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b11 : v 11 := u6x0 (d14556 v h) b6 (neg2 b38) b5 (neg2 b12) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b225 : ¬ v 225 := u4x0 (d14555 v h) b307 b275 b3
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b51 : ¬ v 51 := u4x2 h.g7.c660 (neg2 b35) (neg2 b38) (neg2 b54)
  have b198 : v 198 := u6x2 (d8516 v h) (neg2 b70) b6 b51 (neg2 b199) b5
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b9 : ¬ v 9 := u4x0 h.g0.c23 (neg2 b11) (neg2 b10) (neg2 b12)
  have b37 : ¬ v 37 := u4x2 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b38)
  have b53 : ¬ v 53 := u4x2 h.g4.c331 (neg2 b10) (neg2 b12) (neg2 b54)
  exact u5x5 h.g40.c5158 b9 b37 b153 b53 b225

theorem d14559 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 274 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b306 : v 306 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr z))
  have b2 : ¬ v 2 := u4x3 (d12751 v h) (neg2 b306) (neg2 b274) b261
  exact u2x2 (d12936 v h) b2 (neg2 b274)

theorem d14560 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 38 ∨ v 5 ∨ ¬ v 12 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b22 : ¬ v 22 := u6x0 (d14557 v h) b6 (neg2 b38) b5 (neg2 b12) b3
  have b54 : ¬ v 54 := u6x0 (d14558 v h) b6 (neg2 b38) b5 (neg2 b12) b3
  have b235 : v 235 := u5x4 h.g42.c5591 b22 b127 b163 b54
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b306 : v 306 := u5x1 (d9801 v h) b6 b3 (neg2 b199) (neg2 b235)
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  exact u3x3 (d14559 v h) (neg2 b306) (neg2 b274) b261

theorem d14561 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 35 ∨ v 5 ∨ v 274 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  exact u4x4 (d8250 v h) b1 (neg2 b225) b275 b274

theorem d14562 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ ¬ v 306 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b306 : v 306 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr z))
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  exact u5x5 (d12744 v h) (neg2 b306) (neg2 b266) b261 (neg2 b18) (neg2 b158)

theorem d14563 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 35 ∨ v 5 ∨ ¬ v 12 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u5x0 (d14560 v h) (neg2 b38) b5 (neg2 b12) b3
  exact u4x4 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35) (neg2 b38)

theorem d14598 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 317 ∨ v 345 ∨ v 373 ∨ v 35 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d14602 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 83 ∨ v 317 ∨ v 373 ∨ ¬ v 216 ∨ v 375 ∨ v 319 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b318 : ¬ v 318 := u3x0 h.g49.c6907 (neg2 b216) b39
  have b374 : ¬ v 374 := u3x0 h.g55.c7372 (neg2 b216) b39
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d14607 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 39 ∨ v 83 ∨ v 33 ∨ v 317 ∨ v 37 ∨ v 17 ∨ v 22 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b82 : v 82 := u4x1 h.g15.c1761 b81 b83 b84
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b318 : v 318 := u4x2 h.g50.c6917 (neg2 b82) b317 b319
  have b74 : ¬ v 74 := u3x1 h.g23.c3204 (neg2 b114) b17
  have b212 : v 212 := u2x1 h.g49.c6901 (neg2 b318)
  have b208 : ¬ v 208 := u3x1 h.g49.c6906 (neg2 b318) b37
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b338 : v 338 := u5x2 h.g52.c7091 (neg2 b75) b337 b339 b340
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b180 : v 180 := u2x1 h.g51.c7067 (neg2 b338)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  exact u3x3 h.g46.c6543 (neg2 b274) (neg2 b180) b13

theorem d14608 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 70 ∨ ¬ v 84 ∨ ¬ v 3 ∨ v 115 ∨ v 33 ∨ v 37 ∨ v 17 ∨ v 14 ∨ ¬ v 225 ∨ ¬ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b106 : ¬ v 106 := u2x0 h.g56.c7478 (neg2 b107)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b82 : ¬ v 82 := u3x1 h.g30.c3902 (neg2 b222) b33
  have b74 : ¬ v 74 := u3x1 h.g30.c3900 (neg2 b222) b17
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b6 : v 6 := u5x0 h.g10.c1117 b73 b74 b14 b76
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b25 : ¬ v 25 := u9x8 (d11932 v h) b17 b114 b74 (neg2 b75) (neg2 b6) (neg2 b3) b33 b73
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b7 : v 7 := u5x0 h.g10.c969 b77 b11 (neg2 b67) b80
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d14612 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 303 ∨ ¬ v 95 ∨ ¬ v 274 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b303 : v 303 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b180 : ¬ v 180 := u3x1 h.g46.c6543 (neg2 b274) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b216 : v 216 := u2x1 h.g53.c7216 (neg2 b356)
  exact u3x3 h.g48.c6783 (neg2 b303) (neg2 b216) b13

theorem d14615 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ v 83 ∨ v 33 ∨ v 37 ∨ v 17 ∨ v 22 ∨ v 14 ∨ ¬ v 225 ∨ ¬ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b82 : v 82 := u4x1 h.g15.c1761 b81 b83 b84
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b74 : ¬ v 74 := u3x1 h.g23.c3204 (neg2 b114) b17
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b68 : ¬ v 68 := u3x1 h.g30.c3914 (neg2 b224) b1
  have b76 : ¬ v 76 := u3x1 h.g30.c3916 (neg2 b224) b17
  have b39 : v 39 := u5x3 h.g15.c1831 b33 b37 (neg2 b82) b68
  have b67 : v 67 := u5x3 h.g15.c1825 b33 b37 (neg2 b82) b68
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b6 : v 6 := u5x0 h.g10.c1117 b73 b74 b14 b76
  have b317 : v 317 := u9x4 (d14607 v h) b84 (neg2 b39) b83 b33 b37 b17 b22 (neg2 b225)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b176 : v 176 := u2x1 h.g49.c6893 (neg2 b317)
  have b330 : ¬ v 330 := u3x0 h.g51.c7007 (neg2 b176) b11
  have b274 : ¬ v 274 := u3x0 h.g46.c6542 (neg2 b176) b11
  have b266 : ¬ v 266 := u3x0 h.g45.c6476 (neg2 b176) b22
  have b331 : v 331 := u5x3 h.g51.c7025 (neg2 b67) b329 b330 b332
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b216 : v 216 := u2x1 h.g51.c7009 (neg2 b331)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b23 : v 23 := u3x2 h.g45.c6485 (neg2 b267) (neg2 b216)
  have b9 : v 9 := u3x2 h.g51.c7014 (neg2 b331) (neg2 b208)
  exact u4x4 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b21) (neg2 b23)

theorem d14616 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 67 ∨ v 76 ∨ ¬ v 6 ∨ ¬ v 12 ∨ v 74 ∨ v 33 ∨ v 37 ∨ v 17 ∨ v 223 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b210 : ¬ v 210 := u3x0 h.g29.c3823 (neg2 b67) b11
  have b174 : ¬ v 174 := u3x0 h.g27.c3591 (neg2 b67) b11
  have b246 : ¬ v 246 := u3x0 h.g32.c4055 (neg2 b67) b11
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b38 : v 38 := u6x5 (d11494 v h) b11 b210 b174 b246 (neg2 b84)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b35 : ¬ v 35 := u4x2 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b38)
  have b3 : v 3 := u2x0 (d12925 v h) (neg2 b222)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b14 : v 14 := u11x8 (d14608 v h) (neg2 b107) (neg2 b70) (neg2 b84) (neg2 b3) b115 b33 b37 b17 (neg2 b225) (neg2 b12)
  exact u4x4 h.g3.c278 (neg2 b12) (neg2 b14) (neg2 b38) (neg2 b39)

theorem d14619 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 67 ∨ v 115 ∨ v 33 ∨ v 37 ∨ v 223 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b224 : ¬ v 224 := u3x0 h.g30.c3914 (neg2 b68) b1
  exact u5x5 h.g31.c3921 (neg2 b225) b221 b222 b223 b224

theorem d14620 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 115 ∨ ¬ v 225 ∨ v 33 ∨ v 37 ∨ v 223 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b116 : v 116 := u7x0 (d14619 v h) b67 b115 b33 b37 b223 (neg2 b225)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b66 : v 66 := u5x2 h.g15.c1817 b33 b37 b67 (neg2 b84)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  exact u2x2 (d12947 v h) (neg2 b66) (neg2 b222)

theorem d14621 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 39 ∨ v 83 ∨ v 84 ∨ ¬ v 12 ∨ ¬ v 107 ∨ v 33 ∨ v 37 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b14 : ¬ v 14 := u4x1 h.g3.c278 (neg2 b12) (neg2 b38) (neg2 b39)
  have b4 : ¬ v 4 := u4x0 h.g3.c263 (neg2 b12) (neg2 b34) (neg2 b38)
  have b22 : v 22 := u9x5 (d14615 v h) b84 b83 b33 b37 b17 b14 (neg2 b225) (neg2 b12)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b18 : ¬ v 18 := u4x0 h.g4.c403 (neg2 b22) (neg2 b34) (neg2 b38)
  have b23 : ¬ v 23 := u4x1 h.g5.c418 (neg2 b22) (neg2 b38) (neg2 b39)
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  exact u2x2 h.g51.c7075 (neg2 b339) b216

theorem d14623 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 224 ∨ ¬ v 3 ∨ v 76 ∨ ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 67 ∨ v 74 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b224 : v 224 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b25 : ¬ v 25 := u7x6 (d12203 v h) (neg2 b41) (neg2 b3) b76 b74 (neg2 b6) b73
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u3x1 h.g30.c3917 (neg2 b224) b25
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b41) (neg2 b47)
  have b7 : v 7 := u5x0 h.g10.c969 b77 b11 (neg2 b67) b80
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d14624 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 6 ∨ ¬ v 12 ∨ v 74 ∨ v 33 ∨ v 37 ∨ v 17 ∨ v 223 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b67 : v 67 := u6x0 (d14620 v h) b115 (neg2 b225) b33 b37 b223
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b84 : ¬ v 84 := u11x0 (d14616 v h) (neg2 b67) b76 (neg2 b6) (neg2 b12) b74 b33 b37 b17 b223 (neg2 b225)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b3 : v 3 := u2x0 (d12928 v h) (neg2 b114)
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b41 : ¬ v 41 := u9x0 (d14623 v h) (neg2 b224) (neg2 b3) b76 (neg2 b6) (neg2 b12) (neg2 b67) b74 b73
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u3x1 h.g31.c3919 (neg2 b224) b41
  have b49 : v 49 := u4x3 (d8018 v h) (neg2 b225) b17 b41
  have b86 : ¬ v 86 := u3x1 h.g23.c3206 (neg2 b114) b41
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b25 : ¬ v 25 := u7x6 (d11908 v h) (neg2 b49) b74 b76 (neg2 b6) (neg2 b3) b73
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b55 : v 55 := u5x3 h.g19.c2580 b51 b73 b74 b76
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  have b80 : ¬ v 80 := u3x1 h.g30.c3917 (neg2 b224) b25
  have b14 : ¬ v 14 := u4x1 h.g3.c314 (neg2 b3) (neg2 b49) (neg2 b55)
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  exact u7x7 (d12471 v h) (neg2 b87) (neg2 b8) (neg2 b6) (neg2 b107) b78 b80 b77

theorem d14625 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 75 ∨ v 33 ∨ v 17 ∨ v 223 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b114 : v 114 := u5x2 (d11743 v h) b17 (neg2 b75) b113 (neg2 b76)
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  exact u3x3 h.g30.c3902 (neg2 b222) (neg2 b82) b33

theorem d14626 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ v 6 ∨ ¬ v 12 ∨ ¬ v 107 ∨ v 33 ∨ v 37 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b76 : ¬ v 76 := u6x0 (d14625 v h) (neg2 b75) b33 b17 b223 (neg2 b225)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b3 : v 3 := u2x0 (d12928 v h) (neg2 b114)
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b68 : ¬ v 68 := u3x1 h.g30.c3914 (neg2 b224) b1
  have b84 : ¬ v 84 := u3x1 h.g31.c3918 (neg2 b224) b33
  have b83 : ¬ v 83 := u5x3 h.g15.c1828 b33 b37 (neg2 b82) b68
  have b39 : v 39 := u5x3 h.g15.c1831 b33 b37 (neg2 b82) b68
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b38 : ¬ v 38 := u10x0 (d14621 v h) (neg2 b39) b83 b84 (neg2 b12) (neg2 b107) b33 b37 b17 (neg2 b225)
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b49 : v 49 := u4x1 (d8000 v h) (neg2 b225) b163 b17
  have b199 : v 199 := u5x3 h.g34.c4258 b17 b33 b163 (neg2 b225)
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b22 : v 22 := u5x0 h.g42.c5646 b38 b163 b54 (neg2 b248)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  exact u4x4 h.g2.c222 (neg2 b12) (neg2 b14) (neg2 b22) (neg2 b23)

theorem d14627 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 74 ∨ v 33 ∨ v 37 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b67 : v 67 := u6x0 (d14620 v h) b115 (neg2 b225) b33 b37 b223
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b76 : ¬ v 76 := u6x0 (d14625 v h) (neg2 b75) b33 b17 b223 (neg2 b225)
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b6 : ¬ v 6 := u9x1 (d14624 v h) b76 (neg2 b12) b74 b33 b37 b17 b223 (neg2 b225)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b114 : ¬ v 114 := u8x0 (d14626 v h) b6 (neg2 b12) (neg2 b107) b33 b37 b17 (neg2 b225)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b58 : v 58 := u4x1 (d8391 v h) (neg2 b222) b17 b105
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b38 : ¬ v 38 := u4x2 h.g3.c278 (neg2 b12) (neg2 b14) (neg2 b39)
  have b34 : v 34 := u5x0 h.g16.c1916 b37 b38 b71 (neg2 b84)
  have b63 : ¬ v 63 := u4x3 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b59 : v 59 := u5x0 h.g21.c2905 b73 b74 b63 b76
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b331 : v 331 := u5x3 h.g51.c7025 (neg2 b67) b329 b330 b332
  have b13 : ¬ v 13 := u4x1 h.g0.c26 (neg2 b11) (neg2 b12) (neg2 b14)
  have b216 : v 216 := u2x1 h.g51.c7009 (neg2 b331)
  exact u3x3 h.g46.c6551 (neg2 b275) (neg2 b216) b13

theorem d14628 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 21 ∨ v 6 ∨ ¬ v 67 ∨ v 265 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b331 : v 331 := u5x3 h.g51.c7025 (neg2 b67) b329 b330 b332
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b216 : v 216 := u2x1 h.g51.c7009 (neg2 b331)
  have b9 : v 9 := u3x2 h.g51.c7014 (neg2 b331) (neg2 b208)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b23 : ¬ v 23 := u4x3 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b21)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  exact u3x3 h.g45.c6485 (neg2 b267) (neg2 b216) b23

theorem d14630 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 158 ∨ v 346 ∨ v 318 ∨ v 374 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d14633 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 115 ∨ v 223 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g31.c3918 (neg2 b224) (neg2 b84) b33

theorem d14634 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 12 ∨ v 37 ∨ ¬ v 82 ∨ v 319 ∨ v 265 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b184 : v 184 := u2x1 h.g55.c7357 (neg2 b373)
  have b172 : ¬ v 172 := u3x1 h.g55.c7362 (neg2 b373) b37
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b318 : ¬ v 318 := u3x0 h.g49.c6906 (neg2 b208) b37
  have b317 : v 317 := u4x1 h.g50.c6917 (neg2 b82) b318 b319
  have b176 : v 176 := u2x1 h.g49.c6893 (neg2 b317)
  have b40 : v 40 := u3x2 h.g49.c6900 (neg2 b317) (neg2 b184)
  have b261 : v 261 := u3x2 (d12730 v h) (neg2 b176) b12
  have b38 : v 38 := u3x2 h.g55.c7363 (neg2 b373) (neg2 b176)
  have b22 : v 22 := u4x1 (d11793 v h) (neg2 b176) b265 b12
  have b24 : ¬ v 24 := u4x1 h.g5.c419 (neg2 b22) (neg2 b38) (neg2 b40)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : ¬ v 266 := u3x0 h.g45.c6478 (neg2 b184) b24
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d14635 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 12 ∨ v 37 ∨ ¬ v 34 ∨ ¬ v 82 ∨ ¬ v 5 ∨ v 33 ∨ v 265 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7370 (neg2 b208) b37
  have b318 : ¬ v 318 := u3x0 h.g49.c6906 (neg2 b208) b37
  have b346 : ¬ v 346 := u3x0 h.g52.c7138 (neg2 b208) b37
  have b317 : v 317 := u4x1 h.g50.c6917 (neg2 b82) b318 b319
  have b176 : v 176 := u2x1 h.g49.c6893 (neg2 b317)
  have b261 : v 261 := u3x2 (d12730 v h) (neg2 b176) b12
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  exact u7x7 (d10157 v h) b35 b33 b318 b346 b374 (neg2 b225) (neg2 b163)

theorem d14636 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 224 ∨ ¬ v 67 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b224 : v 224 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b223 : ¬ v 223 := u3x0 h.g30.c3906 (neg2 b67) b1
  have b115 : ¬ v 115 := u3x0 h.g23.c3210 (neg2 b67) b1
  have b74 : ¬ v 74 := u6x0 (d14633 v h) b115 b223 b33 b17 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b84 : ¬ v 84 := u3x1 h.g31.c3918 (neg2 b224) b33
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b68 : ¬ v 68 := u3x1 h.g30.c3914 (neg2 b224) b1
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b12 : ¬ v 12 := u6x0 (d14627 v h) b74 b33 b37 b17 (neg2 b225)
  have b83 : ¬ v 83 := u5x3 h.g15.c1819 b33 b37 b66 b68
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b373 : ¬ v 373 := u7x0 (d14634 v h) b12 b37 (neg2 b82) b319 b265 (neg2 b225)
  have b208 : ¬ v 208 := u9x0 (d14635 v h) b12 b37 (neg2 b34) (neg2 b82) (neg2 b5) b33 b265 (neg2 b225)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b153 : ¬ v 153 := u4x1 (d8590 v h) b1 b276 b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b345 : ¬ v 345 := u3x0 h.g52.c7130 (neg2 b172) b37
  have b317 : ¬ v 317 := u3x0 h.g49.c6898 (neg2 b172) b37
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b22 : v 22 := u9x7 (d14607 v h) b84 (neg2 b39) b83 b33 b317 b37 b17 (neg2 b225)
  have b318 : v 318 := u4x2 h.g50.c6917 (neg2 b82) b317 b319
  have b199 : ¬ v 199 := u7x0 (d14598 v h) b317 b345 b373 b35 b33 (neg2 b225)
  have b189 : ¬ v 189 := u8x4 (d7796 v h) b33 b375 b347 b319 b373 b345 b317
  have b180 : ¬ v 180 := u3x1 h.g46.c6543 (neg2 b274) b13
  have b212 : v 212 := u2x1 h.g49.c6901 (neg2 b318)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b330 : ¬ v 330 := u2x0 h.g50.c7001 b180
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b331 : v 331 := u5x3 h.g51.c7025 (neg2 b67) b329 b330 b332
  have b11 : v 11 := u3x2 h.g51.c7015 (neg2 b331) (neg2 b212)
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  have b18 : ¬ v 18 := u4x2 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b22)
  have b9 : ¬ v 9 := u4x0 h.g0.c51 (neg2 b11) (neg2 b21) (neg2 b22)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b61 : v 61 := u5x4 h.g39.c5154 b9 b37 b153 b189
  have b62 : v 62 := u5x4 h.g42.c5563 b12 b38 b158 (neg2 b212)
  exact u4x4 h.g6.c499 (neg2 b21) (neg2 b22) (neg2 b61) (neg2 b62)

theorem d14637 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 18 ∨ v 121 ∨ ¬ v 34 ∨ ¬ v 274 ∨ ¬ v 37 ∨ v 76 ∨ v 74 ∨ v 118 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b5 : v 5 := u3x2 h.g46.c6540 (neg2 b274) (neg2 b163)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  have b4 : v 4 := u3x2 h.g23.c3236 (neg2 b119) (neg2 b70)
  have b10 : ¬ v 10 := u4x1 h.g3.c262 (neg2 b4) (neg2 b34) (neg2 b37)
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  have b14 : ¬ v 14 := u4x1 h.g3.c264 (neg2 b4) (neg2 b34) (neg2 b39)
  exact u5x5 h.g11.c1180 b6 b10 (neg2 b70) b14 b76

theorem d14638 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 274 ∨ ¬ v 37 ∨ v 74 ∨ v 33 ∨ v 17 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b76 : ¬ v 76 := u6x0 (d14625 v h) (neg2 b75) b33 b17 b223 (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b68 : ¬ v 68 := u3x1 h.g30.c3914 (neg2 b224) b1
  have b84 : ¬ v 84 := u3x1 h.g31.c3918 (neg2 b224) b33
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b18 : ¬ v 18 := u4x0 h.g4.c402 (neg2 b21) (neg2 b34) (neg2 b37)
  have b266 : ¬ v 266 := u10x0 (d14637 v h) b18 b121 (neg2 b34) (neg2 b274) (neg2 b37) b76 b74 b118 b73
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b216 : v 216 := u2x1 h.g51.c7075 (neg2 b339)
  have b19 : v 19 := u3x2 h.g51.c7078 (neg2 b339) (neg2 b199)
  have b23 : v 23 := u3x2 h.g45.c6485 (neg2 b267) (neg2 b216)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b19) (neg2 b21)
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b21) (neg2 b23)
  exact u5x5 h.g10.c1126 b6 b73 (neg2 b70) b14 b76

theorem d14639 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 267 ∨ ¬ v 21 ∨ ¬ v 37 ∨ v 76 ∨ v 74 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b216 : v 216 := u2x1 h.g51.c7075 (neg2 b339)
  have b19 : v 19 := u3x2 h.g51.c7078 (neg2 b339) (neg2 b199)
  have b23 : v 23 := u3x2 h.g45.c6485 (neg2 b267) (neg2 b216)
  have b35 : ¬ v 35 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b37)
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  exact u5x5 h.g16.c1930 b35 b73 b74 b39 b76

end Cached8101.EightSquare
