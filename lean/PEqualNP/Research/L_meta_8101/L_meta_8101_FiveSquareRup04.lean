import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSquareRup03

namespace Cached8101.FiveSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d3470 (v : Nat → Prop) (h : Inputs v) : v 100 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : ¬ v 100 := fun z => rejected (Or.inl z)
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b8 : v 8 := u2x0 (d3459 v h) (neg2 b187)
  have b31 : ¬ v 31 := u3x0 (d3446 v h) (neg2 b8) (neg2 b187)
  have b191 : v 191 := u2x0 (d3463 v h) (neg2 b187)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b29 : ¬ v 29 := u2x0 (d3431 v h) (neg2 b187)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b80 : v 80 := u5x0 (d3214 v h) b247 (neg2 b86) (neg2 b51) b29
  exact u4x4 (d3136 v h) (neg2 b78) (neg2 b80) (neg2 b95) (neg2 b91)

theorem d3471 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected z)
  have b100 : v 100 := u2x0 (d3470 v h) (neg2 b187)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  exact u3x3 (d3469 v h) (neg2 b100) (neg2 b85) (neg2 b187)

theorem d3472 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr z)
  have b29 : v 29 := u3x1 (d3346 v h) (neg2 b96) b3
  exact u3x3 (d3353 v h) (neg2 b96) (neg2 b29) b3

theorem d3473 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr z)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  exact u2x2 (d3472 v h) (neg2 b96) b3

theorem d3474 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 159 ∨ v 144 ∨ ¬ v 18 ∨ ¬ v 96 ∨ ¬ v 91 ∨ ¬ v 31 ∨ ¬ v 248 ∨ v 158 ∨ ¬ v 76 ∨ ¬ v 32 ∨ ¬ v 3 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inl z))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b138 : v 138 := u2x1 (d3076 v h) (neg2 b135)
  have b80 : v 80 := u2x1 h.g6.c855 (neg2 b138)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : ¬ v 36 := u3x2 (d3152 v h) (neg2 b91) (neg2 b60)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b143 : ¬ v 143 := u3x0 h.g6.c902 (neg2 b80) b36
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b29 : v 29 := u3x2 h.g12.c1772 (neg2 b248) (neg2 b105)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b6 : ¬ v 6 := u4x1 h.g1.c170 (neg2 b3) (neg2 b29) (neg2 b31)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b153 : ¬ v 153 := u3x0 h.g6.c960 (neg2 b76) b6
  exact u8x8 (d3403 v h) (neg2 b51) b192 b158 b191 b153 b159 (neg2 b31) (neg2 b96)

theorem d3476 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ v 113 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 248 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  have b30 : v 30 := u3x2 h.g12.c1773 (neg2 b248) (neg2 b110)
  have b23 : v 23 := u3x2 h.g5.c710 (neg2 b114) (neg2 b85)
  exact u4x4 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d3477 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 188 ∨ v 4 ∨ v 208 ∨ v 119 ∨ v 169 ∨ v 149 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b186 : ¬ v 186 := u6x0 (d3326 v h) b208 b169 (neg2 b76) b6 b4
  have b192 : v 192 := u9x3 (d3329 v h) b188 b187 b186 b208 b149 (neg2 b76) b6 b4
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  exact u2x2 h.g8.c1219 (neg2 b192) b115

theorem d3478 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 31 ∨ ¬ v 248 ∨ ¬ v 76 ∨ ¬ v 100 ∨ v 95 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b138 : v 138 := u2x1 (d3076 v h) (neg2 b135)
  have b80 : v 80 := u2x1 h.g6.c855 (neg2 b138)
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b3 : v 3 := u2x0 (d3473 v h) b95
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b60 : ¬ v 60 := u13x0 (d3474 v h) b159 b144 (neg2 b18) (neg2 b96) (neg2 b91) (neg2 b31) (neg2 b248) b158 (neg2 b76) (neg2 b32) (neg2 b3) b191
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b36 : v 36 := u3x2 h.g4.c473 (neg2 b61) (neg2 b80)
  have b4 : ¬ v 4 := u4x1 h.g1.c190 (neg2 b3) (neg2 b36) (neg2 b37)
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b110 : ¬ v 110 := u6x0 (d3476 v h) b113 (neg2 b24) (neg2 b31) (neg2 b248) (neg2 b85)
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b6 : v 6 := u8x0 (d3477 v h) b188 b4 b208 b119 b169 b149 (neg2 b76)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b38 : ¬ v 38 := u4x3 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b36)
  have b114 : v 114 := u10x5 (d3234 v h) b208 b129 b4 b169 b149 b8 (neg2 b76) b164 b10
  have b87 : ¬ v 87 := u3x1 h.g4.c560 (neg2 b96) b38
  exact u2x2 h.g5.c706 (neg2 b114) b87

theorem d3479 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 51 ∨ v 98 ∨ ¬ v 31 ∨ v 158 ∨ ¬ v 76 ∨ ¬ v 100 ∨ v 95 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b94 : ¬ v 94 := u2x0 (d3313 v h) b6
  have b153 : ¬ v 153 := u3x0 h.g6.c960 (neg2 b76) b6
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b192 : v 192 := u8x1 (d3403 v h) (neg2 b51) b158 b191 b153 b159 (neg2 b31) (neg2 b96)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  exact u3x3 (d3072 v h) (neg2 b115) b119 b118

theorem d3480 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 248 ∨ ¬ v 76 ∨ ¬ v 100 ∨ v 95 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b138 : v 138 := u2x1 (d3076 v h) (neg2 b135)
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b80 : v 80 := u2x1 h.g6.c855 (neg2 b138)
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b3 : v 3 := u2x0 (d3473 v h) b95
  have b91 : ¬ v 91 := u9x0 (d3478 v h) (neg2 b31) (neg2 b248) (neg2 b76) (neg2 b100) b95 b8 b191 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b206 : ¬ v 206 := u2x0 h.g10.c1371 (neg2 b69)
  have b207 : ¬ v 207 := u2x0 h.g10.c1384 (neg2 b69)
  have b250 : ¬ v 250 := u2x0 h.g12.c1788 (neg2 b69)
  have b98 : ¬ v 98 := u3x0 h.g4.c583 (neg2 b69) b8
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b6 : v 6 := u9x0 (d3479 v h) (neg2 b51) b98 (neg2 b31) b158 (neg2 b76) (neg2 b100) b95 b191
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b35 : ¬ v 35 := u4x3 h.g1.c183 (neg2 b6) (neg2 b14) (neg2 b31)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b105 : ¬ v 105 := u3x1 h.g12.c1772 (neg2 b248) b29
  have b200 : ¬ v 200 := u3x0 h.g9.c1315 (neg2 b135) b35
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b36 : v 36 := u3x2 h.g6.c902 (neg2 b143) (neg2 b80)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b58 : ¬ v 58 := u3x1 h.g9.c1308 (neg2 b199) b35
  have b49 : v 49 := u3x2 h.g6.c861 (neg2 b138) (neg2 b81)
  have b42 : ¬ v 42 := u4x3 h.g1.c195 (neg2 b3) (neg2 b14) (neg2 b36)
  have b251 : ¬ v 251 := u2x0 h.g12.c1800 b58
  have b43 : ¬ v 43 := u4x2 h.g2.c216 (neg2 b3) (neg2 b14) (neg2 b49)
  have b45 : ¬ v 45 := u4x2 h.g2.c225 (neg2 b6) (neg2 b14) (neg2 b49)
  have b173 : ¬ v 173 := u3x0 h.g7.c1089 (neg2 b80) b42
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b118 : ¬ v 118 := u3x0 h.g5.c736 (neg2 b81) b45
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u4x1 (d2474 v h) b251 b250 b253
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b16 : v 16 := u3x2 h.g9.c1228 (neg2 b193) (neg2 b145)
  have b15 : v 15 := u3x2 h.g9.c1227 (neg2 b193) (neg2 b140)
  have b4 : v 4 := u3x2 h.g10.c1400 (neg2 b209) (neg2 b145)
  exact u4x4 h.g1.c127 (neg2 b3) (neg2 b4) (neg2 b15) (neg2 b16)

theorem d3481 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 76 ∨ ¬ v 100 ∨ v 95 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b3 : v 3 := u2x0 (d3473 v h) b95
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b138 : v 138 := u2x1 (d3076 v h) (neg2 b135)
  have b80 : v 80 := u2x1 h.g6.c855 (neg2 b138)
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b31 : ¬ v 31 := u8x0 (d3480 v h) (neg2 b248) (neg2 b76) (neg2 b100) b95 b8 b191 (neg2 b86)
  have b96 : ¬ v 96 := u3x0 (d3210 v h) b102 b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b115 : ¬ v 115 := u3x1 h.g12.c1774 (neg2 b248) b31
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b61 : ¬ v 61 := u2x0 h.g13.c1905 (neg2 b94)
  have b62 : ¬ v 62 := u2x0 h.g13.c1913 (neg2 b94)
  have b91 : ¬ v 91 := u2x0 h.g13.c1995 (neg2 b94)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b176 : ¬ v 176 := u2x0 h.g7.c1110 (neg2 b70)
  have b186 : ¬ v 186 := u2x0 h.g8.c1155 (neg2 b70)
  have b190 : ¬ v 190 := u2x0 h.g8.c1200 (neg2 b70)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b4 : ¬ v 4 := u4x1 h.g1.c127 (neg2 b3) (neg2 b15) (neg2 b16)
  have b13 : ¬ v 13 := u5x2 (d2257 v h) (neg2 b94) (neg2 b14) (neg2 b51) (neg2 b69)
  have b152 : ¬ v 152 := u3x0 h.g6.c954 (neg2 b70) b17
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b178 : ¬ v 178 := u3x0 h.g8.c1135 (neg2 b135) b13
  have b153 : v 153 := u4x3 (d2467 v h) b152 b154 (neg2 b150)
  have b30 : v 30 := u6x0 (d3280 v h) b148 b113 (neg2 b86) (neg2 b90) b186
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b38 : v 38 := u3x2 h.g7.c964 (neg2 b153) (neg2 b80)
  have b29 : ¬ v 29 := u4x2 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b30)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b36 : ¬ v 36 := u4x2 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b38)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  exact u3x3 h.g6.c902 (neg2 b143) (neg2 b80) b36

theorem d3482 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 200 ∨ v 163 ∨ ¬ v 51 ∨ v 159 ∨ ¬ v 96 ∨ v 196 ∨ v 158 ∨ ¬ v 100 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b199 : ¬ v 199 := u4x3 h.g13.c2128 (neg2 b96) (neg2 b104) (neg2 b192)
  have b195 : ¬ v 195 := u4x3 h.g13.c2098 (neg2 b96) (neg2 b100) (neg2 b192)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b162 : v 162 := u4x1 (d2469 v h) (neg2 b160) b163 b164
  have b157 : v 157 := u4x3 (d2468 v h) b158 (neg2 b155) b159
  have b9 : v 9 := u3x2 h.g7.c1014 (neg2 b162) (neg2 b51)
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  exact u4x4 h.g0.c37 (neg2 b7) (neg2 b9) (neg2 b18) (neg2 b19)

theorem d3483 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 129 ∨ ¬ v 96 ∨ v 98 ∨ ¬ v 31 ∨ v 196 ∨ v 158 ∨ ¬ v 76 ∨ ¬ v 100 ∨ v 95 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b6 : v 6 := u9x0 (d3479 v h) (neg2 b51) b98 (neg2 b31) b158 (neg2 b76) (neg2 b100) b95 b191
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b163 : ¬ v 163 := u3x0 h.g7.c1022 (neg2 b76) b10
  have b128 : ¬ v 128 := u3x0 h.g5.c794 (neg2 b76) b10
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b192 : ¬ v 192 := u9x0 (d3482 v h) b200 b163 (neg2 b51) b159 (neg2 b96) b196 b158 (neg2 b100)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b195 : ¬ v 195 := u4x3 h.g13.c2099 (neg2 b96) (neg2 b100) (neg2 b193)
  have b197 : ¬ v 197 := u8x0 (d2373 v h) b159 (neg2 b104) (neg2 b100) (neg2 b193) (neg2 b51) (neg2 b6) (neg2 b76)
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d3484 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 179 ∨ v 192 ∨ v 6 ∨ v 178 ∨ ¬ v 75 ∨ v 134 ∨ v 169 ∨ ¬ v 76 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b206 : ¬ v 206 := u2x0 h.g10.c1376 (neg2 b74)
  exact u11x11 (d3406 v h) (neg2 b74) b179 b178 (neg2 b75) b192 b206 b134 b191 b169 b6 (neg2 b76)

theorem d3486 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 6 ∨ ¬ v 75 ∨ v 169 ∨ v 159 ∨ v 144 ∨ ¬ v 96 ∨ v 196 ∨ v 158 ∨ ¬ v 76 ∨ ¬ v 100 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b153 : ¬ v 153 := u3x0 h.g6.c960 (neg2 b76) b6
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b204 : ¬ v 204 := u2x0 h.g10.c1354 b130
  have b154 : ¬ v 154 := u2x1 (d2871 v h) (neg2 b96)
  have b22 : ¬ v 22 := u5x2 (d2692 v h) (neg2 b96) (neg2 b29) (neg2 b86) (neg2 b85)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b140 : ¬ v 140 := u6x0 (d3404 v h) b143 b192 b191 b15 b144
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b74 : ¬ v 74 := u10x0 (d3484 v h) b179 b192 b6 b178 (neg2 b75) b134 b169 (neg2 b76) b191
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b157 : ¬ v 157 := u2x0 h.g7.c981 b74
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b190 : v 190 := u4x0 h.g8.c1196 b191 b192 b193
  have b181 : v 181 := u2x1 h.g8.c1197 (neg2 b190)
  have b175 : ¬ v 175 := u3x1 h.g8.c1205 (neg2 b190) b15
  have b206 : ¬ v 206 := u3x0 h.g10.c1379 (neg2 b181) b6
  have b52 : v 52 := u2x1 h.g7.c1098 b175
  have b176 : ¬ v 176 := u2x0 h.g7.c1107 b175
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b195 : ¬ v 195 := u3x0 h.g9.c1258 (neg2 b52) b22
  have b177 : v 177 := u4x1 h.g7.c1106 b176 b178 b179
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b202 : v 202 := u5x1 h.g9.c1331 (neg2 b75) b203 b204 b205
  have b194 : v 194 := u4x0 h.g9.c1241 b195 b196 b197
  have b11 : v 11 := u3x2 h.g8.c1127 (neg2 b177) (neg2 b57)
  have b184 : v 184 := u2x1 h.g9.c1332 (neg2 b202)
  have b5 : v 5 := u3x2 h.g9.c1342 (neg2 b202) (neg2 b181)
  have b27 : ¬ v 27 := u4x3 h.g0.c56 (neg2 b5) (neg2 b11) (neg2 b24)
  exact u3x3 h.g9.c1254 (neg2 b194) (neg2 b184) b27

theorem d3487 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 192 ∨ v 6 ∨ v 178 ∨ ¬ v 75 ∨ v 134 ∨ v 169 ∨ v 159 ∨ v 144 ∨ ¬ v 24 ∨ v 154 ∨ v 196 ∨ ¬ v 76 ∨ v 8 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b153 : ¬ v 153 := u3x0 h.g6.c960 (neg2 b76) b6
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b204 : ¬ v 204 := u2x0 h.g10.c1354 b130
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b140 : ¬ v 140 := u6x0 (d3404 v h) b143 b192 b191 b15 b144
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b74 : ¬ v 74 := u10x0 (d3484 v h) b179 b192 b6 b178 (neg2 b75) b134 b169 (neg2 b76) b191
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b157 : ¬ v 157 := u2x0 h.g7.c981 b74
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b190 : v 190 := u4x0 h.g8.c1196 b191 b192 b193
  have b181 : v 181 := u2x1 h.g8.c1197 (neg2 b190)
  have b175 : ¬ v 175 := u3x1 h.g8.c1205 (neg2 b190) b15
  have b206 : ¬ v 206 := u3x0 h.g10.c1379 (neg2 b181) b6
  have b52 : v 52 := u2x1 h.g7.c1098 b175
  have b176 : ¬ v 176 := u2x0 h.g7.c1107 b175
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b177 : v 177 := u4x1 h.g7.c1106 b176 b178 b179
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b55 : ¬ v 55 := u3x1 h.g10.c1388 (neg2 b207) b8
  have b202 : v 202 := u5x1 h.g9.c1331 (neg2 b75) b203 b204 b205
  have b11 : v 11 := u3x2 h.g8.c1127 (neg2 b177) (neg2 b57)
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b184 : v 184 := u2x1 h.g9.c1332 (neg2 b202)
  have b5 : v 5 := u3x2 h.g9.c1342 (neg2 b202) (neg2 b181)
  have b27 : ¬ v 27 := u4x3 h.g0.c56 (neg2 b5) (neg2 b11) (neg2 b24)
  have b194 : v 194 := u4x0 h.g9.c1241 b195 b196 b197
  exact u3x3 h.g9.c1254 (neg2 b194) (neg2 b184) b27

theorem d3488 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 29 ∨ v 192 ∨ v 6 ∨ v 178 ∨ ¬ v 75 ∨ v 134 ∨ v 169 ∨ ¬ v 96 ∨ ¬ v 76 ∨ ¬ v 104 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b190 : ¬ v 190 := u2x0 h.g8.c1204 (neg2 b74)
  have b198 : ¬ v 198 := u2x0 h.g9.c1294 (neg2 b74)
  have b179 : v 179 := u10x1 (d3484 v h) (neg2 b74) b192 b6 b178 (neg2 b75) b134 b169 (neg2 b76) b191
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b201 : v 201 := u5x1 (d3319 v h) (neg2 b193) (neg2 b104) (neg2 b96) b198
  exact u3x3 h.g9.c1317 (neg2 b201) (neg2 b140) b29

theorem d3489 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 75 ∨ v 169 ∨ v 159 ∨ v 144 ∨ ¬ v 96 ∨ ¬ v 76 ∨ ¬ v 100 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b204 : ¬ v 204 := u2x0 h.g10.c1354 b130
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b154 : ¬ v 154 := u2x1 (d2871 v h) (neg2 b96)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b153 : ¬ v 153 := u3x0 h.g6.c960 (neg2 b76) b6
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b29 : ¬ v 29 := u13x0 (d3486 v h) b6 (neg2 b75) b169 b159 b144 (neg2 b96) b196 b158 (neg2 b76) (neg2 b100) b191 (neg2 b86)
  have b15 : v 15 := u15x0 (d3487 v h) b192 b6 b178 (neg2 b75) b134 b169 b159 b144 (neg2 b24) b154 b196 (neg2 b76) b8 b191
  have b22 : ¬ v 22 := u3x2 (d2864 v h) (neg2 b96) (neg2 b15)
  have b74 : ¬ v 74 := u12x0 (d3488 v h) b29 b192 b6 b178 (neg2 b75) b134 b169 (neg2 b96) (neg2 b76) (neg2 b104) b191
  have b142 : ¬ v 142 := u2x0 h.g6.c888 b74
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b157 : ¬ v 157 := u2x0 h.g7.c981 b74
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b190 : v 190 := u4x0 h.g8.c1196 b191 b192 b193
  have b181 : v 181 := u2x1 h.g8.c1197 (neg2 b190)
  have b206 : ¬ v 206 := u3x0 h.g10.c1379 (neg2 b181) b6
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b55 : ¬ v 55 := u3x1 h.g10.c1388 (neg2 b207) b8
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b194 : v 194 := u4x0 h.g9.c1241 b195 b196 b197
  have b175 : ¬ v 175 := u3x1 h.g9.c1250 (neg2 b194) b22
  have b52 : v 52 := u2x1 h.g7.c1098 b175
  have b176 : ¬ v 176 := u2x0 h.g7.c1107 b175
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b177 : v 177 := u4x1 h.g7.c1106 b176 b178 b179
  have b202 : v 202 := u5x1 h.g9.c1331 (neg2 b75) b203 b204 b205
  have b11 : v 11 := u3x2 h.g8.c1127 (neg2 b177) (neg2 b57)
  have b184 : v 184 := u2x1 h.g9.c1332 (neg2 b202)
  have b5 : v 5 := u3x2 h.g9.c1342 (neg2 b202) (neg2 b181)
  have b27 : ¬ v 27 := u4x3 h.g0.c56 (neg2 b5) (neg2 b11) (neg2 b24)
  exact u3x3 h.g9.c1254 (neg2 b194) (neg2 b184) b27

theorem d3490 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 10 ∨ ¬ v 6 ∨ ¬ v 2 ∨ v 208 ∨ v 129 ∨ v 169 ∨ v 149 ∨ ¬ v 31 ∨ ¬ v 76 ∨ v 164 ∨ v 8 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b4 : ¬ v 4 := u4x2 h.g0.c7 (neg2 b2) (neg2 b5) (neg2 b6)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b114 : v 114 := u10x5 (d3234 v h) b208 b129 b4 b169 b149 b8 (neg2 b76) b164 b10
  exact u3x3 h.g5.c711 (neg2 b114) (neg2 b86) b30

theorem d3491 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 192 ∨ v 5 ∨ v 178 ∨ ¬ v 75 ∨ v 204 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b176 : ¬ v 176 := u2x0 h.g7.c1114 (neg2 b74)
  have b190 : ¬ v 190 := u2x0 h.g8.c1204 (neg2 b74)
  have b202 : ¬ v 202 := u2x0 h.g9.c1339 (neg2 b74)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b179 : ¬ v 179 := u3x0 h.g8.c1138 (neg2 b150) b5
  have b205 : ¬ v 205 := u3x0 h.g10.c1364 (neg2 b150) b5
  have b177 : v 177 := u4x1 h.g7.c1106 b176 b178 b179
  have b203 : v 203 := u5x2 h.g9.c1331 (neg2 b75) b202 b204 b205
  have b52 : v 52 := u2x1 h.g8.c1121 (neg2 b177)
  exact u3x3 h.g9.c1348 (neg2 b203) (neg2 b52) b1

theorem d3492 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 31 ∨ ¬ v 76 ∨ ¬ v 100 ∨ v 95 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b154 : ¬ v 154 := u2x1 (d2871 v h) (neg2 b96)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b204 : ¬ v 204 := u2x0 h.g10.c1354 b130
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b51 : ¬ v 51 := u11x0 (d3483 v h) b129 (neg2 b96) b98 (neg2 b31) b196 b158 (neg2 b76) (neg2 b100) b95 b191
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b6 : v 6 := u11x0 (d3489 v h) (neg2 b75) b169 b159 b144 (neg2 b96) (neg2 b76) (neg2 b100) b8 b191 (neg2 b86)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b5 : ¬ v 5 := u13x0 (d3490 v h) b10 (neg2 b6) (neg2 b2) b208 b129 b169 b149 (neg2 b31) (neg2 b76) b164 b8 (neg2 b86)
  have b118 : ¬ v 118 := u3x0 h.g5.c731 (neg2 b75) b5
  have b153 : ¬ v 153 := u3x0 h.g6.c959 (neg2 b75) b5
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b74 : ¬ v 74 := u7x0 (d3491 v h) b192 b5 b178 (neg2 b75) b204 b191
  have b142 : ¬ v 142 := u2x0 h.g6.c888 b74
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  have b190 : v 190 := u4x0 h.g8.c1196 b191 b192 b193
  have b181 : v 181 := u2x1 h.g8.c1197 (neg2 b190)
  have b176 : ¬ v 176 := u3x0 h.g7.c1116 (neg2 b181) b5
  have b202 : ¬ v 202 := u3x0 h.g9.c1342 (neg2 b181) b5
  have b177 : v 177 := u4x1 h.g7.c1106 b176 b178 b179
  have b203 : v 203 := u5x2 h.g9.c1331 (neg2 b75) b202 b204 b205
  have b52 : v 52 := u2x1 h.g8.c1121 (neg2 b177)
  exact u3x3 h.g9.c1348 (neg2 b203) (neg2 b52) b1

theorem d3493 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 51 ∨ v 98 ∨ ¬ v 31 ∨ v 196 ∨ v 158 ∨ ¬ v 76 ∨ ¬ v 100 ∨ v 95 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b129 : v 129 := u11x1 (d3483 v h) (neg2 b51) (neg2 b96) b98 (neg2 b31) b196 b158 (neg2 b76) (neg2 b100) b95 b191
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  exact u3x3 h.g6.c804 (neg2 b129) (neg2 b86) b33

theorem d3494 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 76 ∨ ¬ v 100 ∨ v 95 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b91 : ¬ v 91 := u8x0 (d3492 v h) (neg2 b31) (neg2 b76) (neg2 b100) b95 b8 b191 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b98 : ¬ v 98 := u3x0 h.g4.c583 (neg2 b69) b8
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b6 : v 6 := u9x0 (d3479 v h) (neg2 b51) b98 (neg2 b31) b158 (neg2 b76) (neg2 b100) b95 b191
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b96 : ¬ v 96 := u11x0 (d3493 v h) (neg2 b51) b98 (neg2 b31) b196 b158 (neg2 b76) (neg2 b100) b95 b191 (neg2 b86)
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b4 : ¬ v 4 := u4x2 h.g0.c7 (neg2 b2) (neg2 b5) (neg2 b6)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  exact u6x6 (d3280 v h) b30 b148 b113 (neg2 b86) (neg2 b90) b186

theorem d3495 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 243 ∨ v 109 ∨ v 24 ∨ ¬ v 94 ∨ v 119 ∨ ¬ v 85 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u2x0 h.g13.c1913 (neg2 b94)
  have b61 : ¬ v 61 := u2x0 h.g13.c1905 (neg2 b94)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b91 : ¬ v 91 := u2x0 h.g13.c1995 (neg2 b94)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b172 : ¬ v 172 := u4x0 (d3197 v h) (neg2 b94) (neg2 b69) (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b242 : ¬ v 242 := u2x0 h.g11.c1715 (neg2 b70)
  have b176 : ¬ v 176 := u2x0 h.g7.c1110 (neg2 b70)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b179 : ¬ v 179 := u4x2 h.g13.c1903 (neg2 b60) (neg2 b94) (neg2 b192)
  have b118 : v 118 := u3x2 (d3072 v h) (neg2 b115) b119
  have b244 : ¬ v 244 := u3x0 h.g12.c1737 (neg2 b115) b24
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b45 : v 45 := u3x2 h.g5.c736 (neg2 b118) (neg2 b81)
  have b43 : v 43 := u3x2 h.g5.c674 (neg2 b108) (neg2 b81)
  exact u4x4 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b43) (neg2 b45)

theorem d3496 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 100 ∨ v 95 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b3 : v 3 := u2x0 (d3473 v h) b95
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b248 : ¬ v 248 := u7x0 (d3481 v h) (neg2 b76) (neg2 b100) b95 b8 b191 (neg2 b86)
  have b31 : ¬ v 31 := u7x0 (d3494 v h) (neg2 b76) (neg2 b100) b95 b8 b191 (neg2 b86)
  have b96 : ¬ v 96 := u3x0 (d3210 v h) b102 b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b61 : ¬ v 61 := u2x0 h.g13.c1905 (neg2 b94)
  have b62 : ¬ v 62 := u2x0 h.g13.c1913 (neg2 b94)
  have b91 : ¬ v 91 := u2x0 h.g13.c1995 (neg2 b94)
  have b186 : ¬ v 186 := u2x0 h.g8.c1155 (neg2 b70)
  have b190 : ¬ v 190 := u2x0 h.g8.c1200 (neg2 b70)
  have b194 : ¬ v 194 := u2x0 h.g9.c1245 (neg2 b70)
  have b198 : ¬ v 198 := u2x0 h.g9.c1290 (neg2 b70)
  have b242 : ¬ v 242 := u2x0 h.g11.c1715 (neg2 b70)
  have b246 : ¬ v 246 := u2x0 h.g12.c1752 (neg2 b70)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b157 : ¬ v 157 := u3x0 h.g7.c984 (neg2 b69) b8
  have b4 : ¬ v 4 := u4x1 h.g1.c127 (neg2 b3) (neg2 b15) (neg2 b16)
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b30 : v 30 := u6x0 (d3280 v h) b148 b113 (neg2 b86) (neg2 b90) b186
  have b23 : v 23 := u7x0 (d3362 v h) b187 (neg2 b85) b113 b148 b147 b186
  have b29 : ¬ v 29 := u4x2 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b30)
  have b33 : ¬ v 33 := u4x3 h.g2.c324 (neg2 b23) (neg2 b26) (neg2 b30)
  have b24 : ¬ v 24 := u4x3 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b23)
  have b25 : ¬ v 25 := u4x1 h.g2.c323 (neg2 b23) (neg2 b30) (neg2 b32)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b192 : ¬ v 192 := u8x0 (d3495 v h) b243 b109 b24 (neg2 b94) b119 (neg2 b85) (neg2 b3)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b201 : ¬ v 201 := u3x0 h.g9.c1319 (neg2 b150) b31
  have b249 : ¬ v 249 := u3x0 h.g12.c1781 (neg2 b150) b31
  have b245 : ¬ v 245 := u3x0 h.g12.c1744 (neg2 b150) b24
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b128 : v 128 := u6x1 (d3092 v h) b33 b198 b201 (neg2 b247) (neg2 b86)
  have b135 : v 135 := u2x1 h.g12.c1734 (neg2 b244)
  have b28 : v 28 := u5x0 (d2176 v h) b194 b197 (neg2 b58) (neg2 b135)
  have b10 : v 10 := u3x2 h.g5.c794 (neg2 b128) (neg2 b76)
  have b138 : v 138 := u2x1 (d3076 v h) (neg2 b135)
  have b14 : ¬ v 14 := u4x1 h.g1.c167 (neg2 b10) (neg2 b26) (neg2 b28)
  exact u3x3 h.g6.c857 (neg2 b138) (neg2 b76) b14

theorem d3497 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 6 ∨ v 149 ∨ ¬ v 96 ∨ v 194 ∨ v 186 ∨ v 147 ∨ ¬ v 100 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b195 : ¬ v 195 := u4x3 h.g13.c2098 (neg2 b96) (neg2 b100) (neg2 b192)
  have b118 : v 118 := u3x2 (d3072 v h) (neg2 b115) b119
  have b188 : ¬ v 188 := u3x0 h.g8.c1176 (neg2 b115) b6
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b155 : ¬ v 155 := u3x1 h.g8.c1184 (neg2 b189) b8
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b45 : v 45 := u3x2 h.g5.c736 (neg2 b118) (neg2 b81)
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b46 : ¬ v 46 := u4x3 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b45)
  have b123 : v 123 := u3x2 (d3073 v h) (neg2 b120) b124
  exact u3x3 h.g5.c767 (neg2 b123) (neg2 b81) b46

theorem d3498 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 109 ∨ ¬ v 96 ∨ ¬ v 90 ∨ ¬ v 100 ∨ v 8 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b98 : ¬ v 98 := u3x0 h.g4.c583 (neg2 b69) b8
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b154 : ¬ v 154 := u2x1 (d2871 v h) (neg2 b96)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b192 : ¬ v 192 := u9x0 (d3497 v h) b6 b149 (neg2 b96) b194 b186 b147 (neg2 b100) b8
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b201 : v 201 := u5x1 (d3319 v h) (neg2 b193) (neg2 b104) (neg2 b96) b198
  have b196 : ¬ v 196 := u4x3 h.g13.c2100 (neg2 b96) (neg2 b100) (neg2 b193)
  have b195 : ¬ v 195 := u4x3 h.g13.c2099 (neg2 b96) (neg2 b100) (neg2 b193)
  have b189 : ¬ v 189 := u3x0 h.g8.c1183 (neg2 b150) b6
  have b153 : v 153 := u4x3 (d2467 v h) b152 b154 (neg2 b150)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b179 : ¬ v 179 := u4x2 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b188)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b38 : v 38 := u3x2 h.g7.c964 (neg2 b153) (neg2 b80)
  exact u12x12 (d2341 v h) (neg2 b38) (neg2 b155) (neg2 b26) (neg2 b160) (neg2 b18) (neg2 b80) (neg2 b24) (neg2 b19) (neg2 b31) (neg2 b32) b88 (neg2 b51)

theorem d3499 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 118 ∨ v 149 ∨ ¬ v 31 ∨ v 186 ∨ v 147 ∨ ¬ v 32 ∨ v 124 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b123 : v 123 := u3x2 (d3073 v h) (neg2 b120) b124
  have b188 : ¬ v 188 := u3x0 h.g8.c1177 (neg2 b120) b8
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b45 : v 45 := u3x2 h.g5.c736 (neg2 b118) (neg2 b81)
  have b46 : v 46 := u3x2 h.g5.c767 (neg2 b123) (neg2 b81)
  exact u4x4 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b45) (neg2 b46)

theorem d3500 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 162 ∨ v 159 ∨ v 149 ∨ ¬ v 96 ∨ ¬ v 51 ∨ v 157 ∨ v 194 ∨ v 186 ∨ v 147 ∨ ¬ v 100 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b195 : ¬ v 195 := u4x3 h.g13.c2098 (neg2 b96) (neg2 b100) (neg2 b192)
  have b118 : v 118 := u3x2 (d3072 v h) (neg2 b115) b119
  have b80 : v 80 := u2x1 h.g5.c730 (neg2 b118)
  have b120 : ¬ v 120 := u9x0 (d3499 v h) (neg2 b118) b149 (neg2 b31) b186 b147 (neg2 b32) b124 b8
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b201 : v 201 := u6x1 (d3425 v h) (neg2 b51) b196 b195 (neg2 b100) (neg2 b104)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b158 : v 158 := u4x0 (d2468 v h) (neg2 b155) b159 b157
  have b40 : v 40 := u3x2 h.g7.c1026 (neg2 b163) (neg2 b80)
  have b39 : v 39 := u3x2 h.g7.c995 (neg2 b158) (neg2 b80)
  exact u4x4 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b39) (neg2 b40)

theorem d3501 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 90 ∨ ¬ v 100 ∨ ¬ v 3 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b98 : ¬ v 98 := u3x0 h.g4.c583 (neg2 b69) b8
  have b157 : ¬ v 157 := u3x0 h.g7.c984 (neg2 b69) b8
  have b226 : ¬ v 226 := u2x0 h.g11.c1557 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b6 : v 6 := u7x0 (d3498 v h) b109 (neg2 b96) (neg2 b90) (neg2 b100) b8 b191
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b162 : ¬ v 162 := u3x0 h.g7.c1015 (neg2 b69) b10
  have b192 : ¬ v 192 := u12x0 (d3500 v h) b162 b159 b149 (neg2 b96) (neg2 b51) b157 b194 b186 b147 (neg2 b100) b8
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b201 : v 201 := u5x1 (d3319 v h) (neg2 b193) (neg2 b104) (neg2 b96) b198
  have b196 : ¬ v 196 := u4x3 h.g13.c2100 (neg2 b96) (neg2 b100) (neg2 b193)
  have b195 : ¬ v 195 := u4x3 h.g13.c2099 (neg2 b96) (neg2 b100) (neg2 b193)
  have b163 : v 163 := u8x2 (d2379 v h) (neg2 b96) (neg2 b85) b162 (neg2 b26) (neg2 b193) b198 (neg2 b104)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b81 : v 81 := u2x1 h.g7.c1020 (neg2 b163)
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b225 : ¬ v 225 := u5x0 (d2609 v h) (neg2 b18) (neg2 b19) (neg2 b160) (neg2 b155)
  have b57 : v 57 := u2x1 h.g11.c1569 (neg2 b227)
  have b27 : v 27 := u8x0 (d2337 v h) b225 b22 b25 b109 (neg2 b85) b144 (neg2 b90)
  have b34 : v 34 := u7x0 (d2344 v h) (neg2 b57) b29 b249 b33 (neg2 b86) (neg2 b90)
  exact u4x4 h.g2.c329 (neg2 b24) (neg2 b27) (neg2 b31) (neg2 b34)

theorem d3502 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 113 ∨ ¬ v 108 ∨ ¬ v 15 ∨ ¬ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b108 : v 108 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g5.c674 (neg2 b108) (neg2 b81)
  have b44 : v 44 := u3x2 h.g5.c705 (neg2 b113) (neg2 b81)
  exact u4x4 h.g2.c295 (neg2 b15) (neg2 b16) (neg2 b43) (neg2 b44)

theorem d3503 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 51 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g7.c1014 (neg2 b162) (neg2 b51)
  have b10 : v 10 := u3x2 h.g7.c1015 (neg2 b162) (neg2 b69)
  exact u4x4 h.g0.c13 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d3504 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 114 ∨ v 7 ∨ v 29 ∨ ¬ v 94 ∨ ¬ v 90 ∨ ¬ v 100 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b162 : ¬ v 162 := u5x0 (d3503 v h) (neg2 b5) (neg2 b6) (neg2 b51) (neg2 b69)
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b172 : ¬ v 172 := u4x0 (d3197 v h) (neg2 b94) (neg2 b69) (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1751 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b179 : ¬ v 179 := u4x2 h.g13.c1903 (neg2 b60) (neg2 b94) (neg2 b192)
  have b189 : ¬ v 189 := u4x2 h.g13.c1993 (neg2 b90) (neg2 b94) (neg2 b192)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b120 : ¬ v 120 := u3x1 h.g8.c1132 (neg2 b178) b7
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b113 : v 113 := u3x2 (d3071 v h) (neg2 b110) b114
  have b81 : ¬ v 81 := u5x0 (d3502 v h) (neg2 b113) (neg2 b108) (neg2 b15) (neg2 b16)
  have b163 : ¬ v 163 := u2x0 h.g7.c1020 b81
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b195 : v 195 := u6x3 (d3425 v h) (neg2 b51) b201 b196 (neg2 b100) (neg2 b104)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b33 : v 33 := u3x2 h.g12.c1769 (neg2 b247) (neg2 b56)
  have b28 : v 28 := u3x2 h.g9.c1263 (neg2 b195) (neg2 b58)
  have b35 : v 35 := u3x2 h.g9.c1308 (neg2 b199) (neg2 b58)
  exact u4x4 h.g3.c335 (neg2 b26) (neg2 b28) (neg2 b33) (neg2 b35)

theorem d3505 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ v 149 ∨ v 144 ∨ v 7 ∨ ¬ v 70 ∨ v 186 ∨ v 176 ∨ v 147 ∨ v 142 ∨ ¬ v 60 ∨ v 124 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b123 : v 123 := u3x2 (d3073 v h) (neg2 b120) b124
  have b188 : ¬ v 188 := u3x0 h.g8.c1177 (neg2 b120) b8
  have b178 : ¬ v 178 := u3x0 h.g8.c1132 (neg2 b120) b7
  have b80 : v 80 := u2x1 h.g5.c761 (neg2 b123)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b37 : v 37 := u3x2 h.g6.c933 (neg2 b148) (neg2 b80)
  have b36 : v 36 := u3x2 h.g6.c902 (neg2 b143) (neg2 b80)
  exact u4x4 (d3202 v h) (neg2 b70) (neg2 b37) (neg2 b60) (neg2 b36)

theorem d3506 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 33 ∨ v 25 ∨ ¬ v 24 ∨ ¬ v 150 ∨ ¬ v 31 ∨ ¬ v 6 ∨ ¬ v 90 ∨ ¬ v 85 ∨ ¬ v 3 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  have b225 : ¬ v 225 := u5x0 (d2243 v h) (neg2 b6) (neg2 b150) (neg2 b140) (neg2 b3)
  have b27 : v 27 := u8x0 (d2337 v h) b225 b22 b25 b109 (neg2 b85) b144 (neg2 b90)
  have b34 : ¬ v 34 := u4x3 h.g2.c329 (neg2 b24) (neg2 b27) (neg2 b31)
  have b57 : ¬ v 57 := u7x1 (d2344 v h) b34 b29 b249 b33 (neg2 b86) (neg2 b90)
  exact u7x7 (d2338 v h) b57 b34 b225 b33 b29 (neg2 b86) (neg2 b90)

theorem d3507 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 81 ∨ v 196 ∨ ¬ v 150 ∨ ¬ v 31 ∨ ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 90 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 3 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b140 : ¬ v 140 := u11x0 (d3506 v h) b33 b25 (neg2 b24) (neg2 b150) (neg2 b31) (neg2 b6) (neg2 b90) (neg2 b85) (neg2 b3) (neg2 b86)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b113 : ¬ v 113 := u5x1 (d3502 v h) (neg2 b81) (neg2 b108) (neg2 b15) (neg2 b16)
  exact u7x7 (d3098 v h) b23 b25 b196 b244 (neg2 b85) b113 (neg2 b51)

theorem d3508 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 143 ∨ ¬ v 153 ∨ ¬ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b143 : v 143 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : v 38 := u3x2 h.g7.c964 (neg2 b153) (neg2 b80)
  have b36 : v 36 := u3x2 h.g6.c902 (neg2 b143) (neg2 b80)
  exact u4x4 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b36) (neg2 b38)

theorem d3509 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 24 ∨ ¬ v 153 ∨ v 196 ∨ v 29 ∨ ¬ v 6 ∨ ¬ v 51 ∨ v 198 ∨ v 142 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 3 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b80 : ¬ v 80 := u5x0 (d3508 v h) (neg2 b143) (neg2 b153) (neg2 b6) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b247 : v 247 := u5x1 (d3214 v h) b80 (neg2 b86) (neg2 b51) b29
  have b33 : v 33 := u6x0 (d3092 v h) b128 b198 b201 (neg2 b247) (neg2 b86)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b25 : ¬ v 25 := u4x0 h.g3.c331 (neg2 b26) (neg2 b32) (neg2 b33)
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  exact u8x8 (d3097 v h) b24 b25 (neg2 b85) b196 b191 (neg2 b51) b118 b244

theorem d3510 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ v 196 ∨ ¬ v 150 ∨ ¬ v 31 ∨ ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 90 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 3 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b81 : v 81 := u2x1 h.g6.c958 (neg2 b153)
  have b24 : ¬ v 24 := u15x0 (d3507 v h) (neg2 b81) b196 (neg2 b150) (neg2 b31) (neg2 b15) (neg2 b16) (neg2 b5) (neg2 b6) (neg2 b90) (neg2 b26) (neg2 b32) (neg2 b85) (neg2 b3) (neg2 b86)
  have b140 : ¬ v 140 := u15x0 (d3509 v h) b24 (neg2 b153) b196 b29 (neg2 b6) (neg2 b51) b198 b142 (neg2 b26) (neg2 b32) (neg2 b85) (neg2 b3) b191 (neg2 b86)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b113 : ¬ v 113 := u5x1 (d3502 v h) (neg2 b81) (neg2 b108) (neg2 b15) (neg2 b16)
  have b38 : v 38 := u3x2 h.g7.c964 (neg2 b153) (neg2 b80)
  have b148 : v 148 := u6x1 (d3280 v h) b30 b113 (neg2 b86) (neg2 b90) b186
  have b37 : ¬ v 37 := u4x2 h.g0.c91 (neg2 b2) (neg2 b5) (neg2 b38)
  exact u3x3 h.g6.c933 (neg2 b148) (neg2 b80) b37

theorem d3511 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 94 ∨ ¬ v 90 ∨ ¬ v 100 ∨ ¬ v 3 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b162 : ¬ v 162 := u5x0 (d3503 v h) (neg2 b5) (neg2 b6) (neg2 b51) (neg2 b69)
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b17 : ¬ v 17 := u4x3 h.g0.c28 (neg2 b2) (neg2 b5) (neg2 b16)
  have b152 : ¬ v 152 := u3x0 h.g6.c954 (neg2 b70) b17
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1751 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 h.g11.c1714 (neg2 b69)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b7 : ¬ v 7 := u4x1 h.g0.c75 (neg2 b5) (neg2 b31) (neg2 b32)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b192 : ¬ v 192 := u8x0 (d3504 v h) b114 b7 b29 (neg2 b94) (neg2 b90) (neg2 b100) (neg2 b86)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b120 : ¬ v 120 := u12x0 (d3505 v h) b149 b144 b7 (neg2 b70) b186 b176 b147 b142 (neg2 b60) b124 b8
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b153 : ¬ v 153 := u15x0 (d3510 v h) b196 (neg2 b150) (neg2 b31) (neg2 b15) (neg2 b16) (neg2 b5) (neg2 b6) (neg2 b90) (neg2 b26) (neg2 b32) (neg2 b85) (neg2 b3) b191 (neg2 b86)
  have b154 : v 154 := u4x1 (d2467 v h) b152 (neg2 b150) b153
  have b24 : v 24 := u3x2 h.g7.c969 (neg2 b154) (neg2 b85)
  have b25 : ¬ v 25 := u5x2 (d2858 v h) (neg2 b154) (neg2 b86) (neg2 b32) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b81 : ¬ v 81 := u15x1 (d3507 v h) (neg2 b24) b196 (neg2 b150) (neg2 b31) (neg2 b15) (neg2 b16) (neg2 b5) (neg2 b6) (neg2 b90) (neg2 b26) (neg2 b32) (neg2 b85) (neg2 b3) (neg2 b86)
  have b140 : ¬ v 140 := u11x0 (d3506 v h) b33 b25 (neg2 b24) (neg2 b150) (neg2 b31) (neg2 b6) (neg2 b90) (neg2 b85) (neg2 b3) (neg2 b86)
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b163 : ¬ v 163 := u2x0 h.g7.c1020 b81
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b108 : v 108 := u7x2 (d2270 v h) (neg2 b90) b143 b109 b144 (neg2 b60) b176
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  exact u14x14 (d3260 v h) (neg2 b199) (neg2 b80) b244 b248 b25 b33 (neg2 b24) (neg2 b100) (neg2 b31) b246 b242 b222 b194 (neg2 b104)

theorem d3512 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ v 31 ∨ ¬ v 94 ∨ ¬ v 90 ∨ ¬ v 26 ∨ ¬ v 32 ∨ v 124 ∨ ¬ v 85 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b17 : ¬ v 17 := u4x3 h.g0.c28 (neg2 b2) (neg2 b5) (neg2 b16)
  have b152 : ¬ v 152 := u3x0 h.g6.c954 (neg2 b70) b17
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b123 : v 123 := u3x2 (d3073 v h) (neg2 b120) b124
  have b188 : ¬ v 188 := u3x0 h.g8.c1177 (neg2 b120) b8
  have b80 : v 80 := u2x1 h.g5.c761 (neg2 b123)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b192 : ¬ v 192 := u4x3 h.g13.c1993 (neg2 b90) (neg2 b94) (neg2 b189)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b249 : ¬ v 249 := u3x0 h.g12.c1781 (neg2 b150) b31
  have b153 : v 153 := u4x3 (d2467 v h) b152 b154 (neg2 b150)
  have b38 : v 38 := u3x2 h.g7.c964 (neg2 b153) (neg2 b80)
  have b37 : ¬ v 37 := u4x2 h.g0.c91 (neg2 b2) (neg2 b5) (neg2 b38)
  have b148 : ¬ v 148 := u3x0 h.g6.c933 (neg2 b80) b37
  have b225 : ¬ v 225 := u3x0 h.g11.c1549 (neg2 b145) b37
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b223 : v 223 := u4x0 (d2472 v h) b225 (neg2 b80) b222
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b23 : v 23 := u3x2 h.g6.c938 (neg2 b149) (neg2 b85)
  have b144 : ¬ v 144 := u4x3 (d3018 v h) (neg2 b85) (neg2 b86) (neg2 b149)
  have b87 : ¬ v 87 := u3x1 h.g6.c940 (neg2 b149) b37
  have b57 : v 57 := u2x1 h.g11.c1531 (neg2 b223)
  have b29 : ¬ v 29 := u4x2 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b30)
  have b33 : ¬ v 33 := u4x3 h.g2.c324 (neg2 b23) (neg2 b26) (neg2 b30)
  have b22 : ¬ v 22 := u4x2 h.g2.c232 (neg2 b15) (neg2 b16) (neg2 b23)
  have b25 : ¬ v 25 := u4x1 h.g2.c323 (neg2 b23) (neg2 b30) (neg2 b32)
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b34 : v 34 := u7x0 (d2344 v h) (neg2 b57) b29 b249 b33 (neg2 b86) (neg2 b90)
  have b27 : v 27 := u8x0 (d2337 v h) b225 b22 b25 b109 (neg2 b85) b144 (neg2 b90)
  exact u4x4 h.g2.c325 (neg2 b23) (neg2 b27) (neg2 b30) (neg2 b34)

theorem d3513 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 113 ∨ ¬ v 105 ∨ v 200 ∨ v 248 ∨ v 196 ∨ v 162 ∨ ¬ v 15 ∨ ¬ v 16 ∨ v 172 ∨ ¬ v 51 ∨ v 246 ∨ v 242 ∨ v 198 ∨ ¬ v 100 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b109 : ¬ v 109 := u3x0 h.g5.c679 (neg2 b85) b22
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b81 : ¬ v 81 := u5x0 (d3502 v h) (neg2 b113) (neg2 b108) (neg2 b15) (neg2 b16)
  have b163 : ¬ v 163 := u2x0 h.g7.c1020 b81
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b195 : v 195 := u6x3 (d3425 v h) (neg2 b51) b201 b196 (neg2 b100) (neg2 b104)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  have b33 : v 33 := u3x2 h.g12.c1769 (neg2 b247) (neg2 b56)
  exact u4x4 h.g3.c331 (neg2 b25) (neg2 b26) (neg2 b32) (neg2 b33)

theorem d3515 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 244 ∨ v 25 ∨ v 196 ∨ v 172 ∨ v 157 ∨ v 242 ∨ v 194 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b158 : ¬ v 158 := u2x0 h.g7.c989 b81
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  exact u3x3 h.g12.c1731 (neg2 b243) (neg2 b55) b25

theorem d3516 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 110 ∨ ¬ v 105 ∨ ¬ v 118 ∨ v 200 ∨ v 248 ∨ ¬ v 115 ∨ v 196 ∨ v 162 ∨ ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 5 ∨ v 172 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 51 ∨ v 157 ∨ v 246 ∨ v 242 ∨ v 198 ∨ v 194 ∨ ¬ v 100 ∨ ¬ v 3 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b113 : v 113 := u3x2 (d3071 v h) (neg2 b110) b114
  have b22 : v 22 := u16x0 (d3513 v h) (neg2 b113) (neg2 b105) b200 b248 b196 b162 (neg2 b15) (neg2 b16) b172 (neg2 b51) b246 b242 b198 (neg2 b100) (neg2 b86)
  have b24 : ¬ v 24 := u4x3 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b22)
  have b25 : ¬ v 25 := u4x1 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b244 : ¬ v 244 := u3x0 h.g12.c1737 (neg2 b115) b24
  have b81 : v 81 := u9x0 (d3515 v h) b244 b25 b196 b172 b157 b242 b194 (neg2 b85)
  have b45 : v 45 := u3x2 h.g5.c736 (neg2 b118) (neg2 b81)
  have b44 : v 44 := u3x2 h.g5.c705 (neg2 b113) (neg2 b81)
  exact u4x4 h.g1.c112 (neg2 b2) (neg2 b5) (neg2 b44) (neg2 b45)

theorem d3517 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 110 ∨ ¬ v 105 ∨ v 200 ∨ v 248 ∨ v 196 ∨ v 162 ∨ ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 5 ∨ v 172 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 51 ∨ v 246 ∨ v 242 ∨ v 198 ∨ ¬ v 100 ∨ ¬ v 3 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b113 : ¬ v 113 := u16x1 (d3513 v h) b22 (neg2 b105) b200 b248 b196 b162 (neg2 b15) (neg2 b16) b172 (neg2 b51) b246 b242 b198 (neg2 b100) (neg2 b86)
  have b114 : ¬ v 114 := u3x0 h.g5.c710 (neg2 b85) b23
  exact u3x3 (d3071 v h) (neg2 b110) b114 b113

theorem d3518 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 244 ∨ v 200 ∨ v 248 ∨ v 196 ∨ v 162 ∨ v 172 ∨ v 157 ∨ v 246 ∨ v 242 ∨ v 198 ∨ v 194 ∨ ¬ v 26 ∨ ¬ v 32 ∨ v 164 ∨ ¬ v 85 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inl z))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b163 : ¬ v 163 := u2x0 h.g7.c1020 b81
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b25 : v 25 := u9x2 (d3515 v h) b81 b244 b196 b172 b157 b242 b194 (neg2 b85)
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b33 : ¬ v 33 := u4x3 h.g3.c331 (neg2 b25) (neg2 b26) (neg2 b32)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  exact u3x3 h.g12.c1769 (neg2 b247) (neg2 b56) b33

theorem d3519 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 196 ∨ v 31 ∨ ¬ v 94 ∨ v 157 ∨ ¬ v 90 ∨ ¬ v 100 ∨ ¬ v 3 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b162 : ¬ v 162 := u5x0 (d3503 v h) (neg2 b5) (neg2 b6) (neg2 b51) (neg2 b69)
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b172 : ¬ v 172 := u4x0 (d3197 v h) (neg2 b94) (neg2 b69) (neg2 b51)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1751 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 h.g11.c1714 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b179 : ¬ v 179 := u4x2 h.g13.c1903 (neg2 b60) (neg2 b94) (neg2 b192)
  have b189 : ¬ v 189 := u4x2 h.g13.c1993 (neg2 b90) (neg2 b94) (neg2 b192)
  have b248 : ¬ v 248 := u3x0 h.g12.c1774 (neg2 b115) b31
  have b200 : ¬ v 200 := u3x0 h.g9.c1312 (neg2 b115) b31
  have b118 : v 118 := u3x2 (d3072 v h) (neg2 b115) b119
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b29 : ¬ v 29 := u24x0 (d3516 v h) (neg2 b110) (neg2 b105) (neg2 b118) b200 b248 (neg2 b115) b196 b162 (neg2 b15) (neg2 b16) (neg2 b5) b172 (neg2 b6) (neg2 b2) (neg2 b51) b157 b246 b242 b198 b194 (neg2 b100) (neg2 b3) (neg2 b86)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b24 : ¬ v 24 := u20x0 (d3517 v h) (neg2 b110) (neg2 b105) b200 b248 b196 b162 (neg2 b15) (neg2 b16) (neg2 b5) b172 (neg2 b6) (neg2 b2) (neg2 b51) b246 b242 b198 (neg2 b100) (neg2 b3) (neg2 b86)
  have b244 : ¬ v 244 := u3x0 h.g12.c1737 (neg2 b115) b24
  have b81 : v 81 := u17x0 (d3518 v h) b244 b200 b248 b196 b162 b172 b157 b246 b242 b198 b194 (neg2 b26) (neg2 b32) b164 (neg2 b85) (neg2 b86)
  have b45 : v 45 := u3x2 h.g5.c736 (neg2 b118) (neg2 b81)
  have b43 : v 43 := u3x2 h.g5.c674 (neg2 b108) (neg2 b81)
  exact u4x4 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b43) (neg2 b45)

theorem d3520 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 22 ∨ ¬ v 153 ∨ ¬ v 150 ∨ v 196 ∨ v 31 ∨ ¬ v 6 ∨ ¬ v 51 ∨ v 142 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 3 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b144 : ¬ v 144 := u3x0 h.g6.c907 (neg2 b85) b22
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b80 : ¬ v 80 := u5x0 (d3508 v h) (neg2 b143) (neg2 b153) (neg2 b6) (neg2 b3)
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b33 : v 33 := u6x1 (d3053 v h) (neg2 b150) b31 b80 (neg2 b86) (neg2 b51)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b25 : ¬ v 25 := u4x0 h.g3.c331 (neg2 b26) (neg2 b32) (neg2 b33)
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  exact u7x7 (d2486 v h) (neg2 b140) b244 b196 b22 b25 (neg2 b85) (neg2 b51)

theorem d3521 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 153 ∨ ¬ v 150 ∨ v 196 ∨ v 31 ∨ ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 51 ∨ v 186 ∨ v 176 ∨ v 147 ∨ v 142 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 3 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b81 : v 81 := u2x1 h.g6.c958 (neg2 b153)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b109 : ¬ v 109 := u3x0 h.g5.c679 (neg2 b85) b22
  have b140 : ¬ v 140 := u14x0 (d3520 v h) b22 (neg2 b153) (neg2 b150) b196 b31 (neg2 b6) (neg2 b51) b142 (neg2 b26) (neg2 b32) (neg2 b85) (neg2 b3) (neg2 b86)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b113 : ¬ v 113 := u5x1 (d3502 v h) (neg2 b81) (neg2 b108) (neg2 b15) (neg2 b16)
  have b38 : v 38 := u3x2 h.g7.c964 (neg2 b153) (neg2 b80)
  have b148 : v 148 := u7x4 (d3362 v h) b23 b187 (neg2 b85) b113 b147 b186
  have b37 : ¬ v 37 := u4x2 h.g0.c91 (neg2 b2) (neg2 b5) (neg2 b38)
  exact u3x3 h.g6.c933 (neg2 b148) (neg2 b80) b37

theorem d3522 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 153 ∨ ¬ v 150 ∨ v 196 ∨ v 31 ∨ ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 90 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 3 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b24 : ¬ v 24 := u20x0 (d3521 v h) (neg2 b153) (neg2 b150) b196 b31 (neg2 b15) (neg2 b16) (neg2 b5) (neg2 b6) (neg2 b2) (neg2 b51) b186 b176 b147 b142 (neg2 b26) (neg2 b32) (neg2 b85) (neg2 b3) (neg2 b86)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b29 : v 29 := u15x4 (d3509 v h) (neg2 b140) b24 (neg2 b153) b196 (neg2 b6) (neg2 b51) b198 b142 (neg2 b26) (neg2 b32) (neg2 b85) (neg2 b3) b191 (neg2 b86)
  have b22 : v 22 := u14x1 (d3520 v h) (neg2 b140) (neg2 b153) (neg2 b150) b196 b31 (neg2 b6) (neg2 b51) b142 (neg2 b26) (neg2 b32) (neg2 b85) (neg2 b3) (neg2 b86)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b33 : ¬ v 33 := u4x3 h.g2.c319 (neg2 b22) (neg2 b26) (neg2 b29)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b80 : v 80 := u6x3 (d3053 v h) (neg2 b150) b33 b31 (neg2 b86) (neg2 b51)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b38 : v 38 := u3x2 h.g7.c964 (neg2 b153) (neg2 b80)
  have b37 : v 37 := u3x2 h.g6.c933 (neg2 b148) (neg2 b80)
  exact u4x4 h.g0.c91 (neg2 b2) (neg2 b5) (neg2 b37) (neg2 b38)

theorem d3523 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ v 30 ∨ ¬ v 153 ∨ ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 5 ∨ ¬ v 90 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b108 : v 108 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : v 81 := u2x1 h.g6.c958 (neg2 b153)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b113 : ¬ v 113 := u5x1 (d3502 v h) (neg2 b81) (neg2 b108) (neg2 b15) (neg2 b16)
  have b38 : v 38 := u3x2 h.g7.c964 (neg2 b153) (neg2 b80)
  have b148 : v 148 := u6x1 (d3280 v h) b30 b113 (neg2 b86) (neg2 b90) b186
  have b37 : ¬ v 37 := u4x2 h.g0.c91 (neg2 b2) (neg2 b5) (neg2 b38)
  exact u3x3 h.g6.c933 (neg2 b148) (neg2 b80) b37

theorem d3524 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 178 ∨ v 197 ∨ ¬ v 153 ∨ ¬ v 150 ∨ v 31 ∨ ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 5 ∨ ¬ v 90 ∨ ¬ v 100 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b81 : v 81 := u2x1 h.g6.c958 (neg2 b153)
  have b201 : ¬ v 201 := u3x0 h.g9.c1319 (neg2 b150) b31
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b108 : ¬ v 108 := u8x0 (d3523 v h) b30 (neg2 b153) (neg2 b15) (neg2 b16) (neg2 b5) (neg2 b90) (neg2 b86)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b33 : ¬ v 33 := u4x3 h.g2.c319 (neg2 b22) (neg2 b26) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g2.c232 (neg2 b15) (neg2 b16) (neg2 b22)
  have b80 : v 80 := u6x3 (d3053 v h) (neg2 b150) b33 b31 (neg2 b86) (neg2 b51)
  have b38 : v 38 := u3x2 h.g7.c964 (neg2 b153) (neg2 b80)
  have b37 : ¬ v 37 := u4x2 h.g0.c91 (neg2 b2) (neg2 b5) (neg2 b38)
  have b9 : ¬ v 9 := u4x1 h.g0.c97 (neg2 b5) (neg2 b38) (neg2 b40)
  have b7 : ¬ v 7 := u4x1 h.g0.c96 (neg2 b5) (neg2 b38) (neg2 b39)
  have b148 : ¬ v 148 := u3x0 h.g6.c933 (neg2 b80) b37
  have b43 : v 43 := u11x1 (d3249 v h) (neg2 b178) (neg2 b81) b197 b201 b7 (neg2 b85) (neg2 b29) b9 b108 (neg2 b51)
  have b113 : v 113 := u7x3 (d3362 v h) b23 b187 (neg2 b85) b148 b147 b186
  have b44 : ¬ v 44 := u4x3 h.g2.c295 (neg2 b15) (neg2 b16) (neg2 b43)
  exact u3x3 h.g5.c705 (neg2 b113) (neg2 b81) b44

theorem d3525 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 95 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u2x0 (d3473 v h) b95
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b76 : ¬ v 76 := u6x0 (d3496 v h) (neg2 b100) b95 b8 b191 (neg2 b86)
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b246 : ¬ v 246 := u2x0 h.g12.c1751 (neg2 b69)
  have b157 : ¬ v 157 := u3x0 h.g7.c984 (neg2 b69) b8
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b96 : ¬ v 96 := u7x0 (d3501 v h) (neg2 b90) (neg2 b100) (neg2 b3) b8 b191 (neg2 b86)
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b17 : ¬ v 17 := u4x3 h.g0.c28 (neg2 b2) (neg2 b5) (neg2 b16)
  have b152 : ¬ v 152 := u3x0 h.g6.c954 (neg2 b70) b17
  have b31 : ¬ v 31 := u8x0 (d3511 v h) (neg2 b94) (neg2 b90) (neg2 b100) (neg2 b3) b8 b191 (neg2 b86)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b120 : ¬ v 120 := u11x0 (d3512 v h) b31 (neg2 b94) (neg2 b90) (neg2 b26) (neg2 b32) b124 (neg2 b85) b8 b191 (neg2 b86)
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b192 : ¬ v 192 := u9x0 (d3519 v h) b196 b31 (neg2 b94) b157 (neg2 b90) (neg2 b100) (neg2 b3) (neg2 b86)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b201 : ¬ v 201 := u3x0 h.g9.c1319 (neg2 b150) b31
  have b249 : ¬ v 249 := u3x0 h.g12.c1781 (neg2 b150) b31
  have b153 : v 153 := u4x3 (d2467 v h) b152 b154 (neg2 b150)
  have b195 : v 195 := u6x3 (d3425 v h) (neg2 b51) b201 b196 (neg2 b100) (neg2 b104)
  have b24 : ¬ v 24 := u20x0 (d3521 v h) (neg2 b153) (neg2 b150) b196 b31 (neg2 b15) (neg2 b16) (neg2 b5) (neg2 b6) (neg2 b2) (neg2 b51) b186 b176 b147 b142 (neg2 b26) (neg2 b32) (neg2 b85) (neg2 b3) (neg2 b86)
  have b197 : ¬ v 197 := u3x0 h.g9.c1274 (neg2 b150) b24
  have b179 : ¬ v 179 := u16x0 (d3522 v h) (neg2 b153) (neg2 b150) b196 b31 (neg2 b15) (neg2 b16) (neg2 b5) (neg2 b6) (neg2 b90) (neg2 b26) (neg2 b32) (neg2 b85) (neg2 b3) b191 (neg2 b86)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b29 : ¬ v 29 := u12x0 (d3524 v h) (neg2 b178) b197 (neg2 b153) (neg2 b150) b31 (neg2 b15) (neg2 b16) (neg2 b5) (neg2 b90) (neg2 b100) (neg2 b86)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b33 : v 33 := u3x2 h.g12.c1769 (neg2 b247) (neg2 b56)
  have b28 : v 28 := u3x2 h.g9.c1263 (neg2 b195) (neg2 b58)
  have b35 : v 35 := u3x2 h.g9.c1308 (neg2 b199) (neg2 b58)
  exact u4x4 h.g3.c335 (neg2 b26) (neg2 b28) (neg2 b33) (neg2 b35)

theorem d3526 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 90 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 78 ∨ v 186 ∨ ¬ v 3 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b22 : v 22 := u5x0 (d2651 v h) b29 (neg2 b90) (neg2 b86) (neg2 b78)
  have b23 : ¬ v 23 := u4x3 h.g2.c232 (neg2 b15) (neg2 b16) (neg2 b22)
  have b113 : ¬ v 113 := u3x0 h.g5.c703 (neg2 b78) b23
  have b148 : ¬ v 148 := u3x0 h.g6.c931 (neg2 b78) b23
  exact u6x6 (d3280 v h) b30 b148 b113 (neg2 b86) (neg2 b90) b186

theorem d3529 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 90 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 78 ∨ v 186 ∨ ¬ v 3 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b29 : v 29 := u5x1 (d2651 v h) b22 (neg2 b90) (neg2 b86) (neg2 b78)
  have b113 : ¬ v 113 := u3x0 h.g5.c703 (neg2 b78) b23
  have b148 : ¬ v 148 := u3x0 h.g6.c931 (neg2 b78) b23
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  exact u6x6 (d3280 v h) b30 b148 b113 (neg2 b86) (neg2 b90) b186

theorem d3530 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u2x0 (d3473 v h) b95
  have b100 : ¬ v 100 := u5x0 (d3525 v h) b95 b8 b191 (neg2 b86)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b76 : ¬ v 76 := u3x1 h.g4.c590 (neg2 b99) b8
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b152 : ¬ v 152 := u3x0 h.g6.c954 (neg2 b70) b17
  have b31 : ¬ v 31 := u11x0 (d3526 v h) (neg2 b2) (neg2 b15) (neg2 b16) (neg2 b90) (neg2 b5) (neg2 b6) (neg2 b78) b186 (neg2 b3) (neg2 b86)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b24 : ¬ v 24 := u11x0 (d3529 v h) (neg2 b2) (neg2 b15) (neg2 b16) (neg2 b90) (neg2 b5) (neg2 b6) (neg2 b78) b186 (neg2 b3) (neg2 b86)
  have b153 : ¬ v 153 := u3x0 h.g6.c962 (neg2 b78) b24
  have b118 : ¬ v 118 := u3x0 h.g5.c734 (neg2 b78) b24
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d3531 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 5 ∨ v 143 ∨ ¬ v 60 ∨ ¬ v 91 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b36 : ¬ v 36 := u3x2 (d3152 v h) (neg2 b91) (neg2 b60)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b189 : ¬ v 189 := u4x2 h.g13.c2001 (neg2 b91) (neg2 b95) (neg2 b192)
  have b178 : ¬ v 178 := u3x0 h.g8.c1131 (neg2 b115) b5
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b87 : v 87 := u2x1 h.g5.c706 (neg2 b114)
  exact u3x3 h.g6.c909 (neg2 b144) (neg2 b87) b36

theorem d3532 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 159 ∨ v 3 ∨ ¬ v 60 ∨ v 196 ∨ ¬ v 91 ∨ ¬ v 100 ∨ ¬ v 95 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b192 : ¬ v 192 := u6x0 (d3531 v h) b5 b143 (neg2 b60) (neg2 b91) (neg2 b95)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b197 : ¬ v 197 := u8x0 (d2373 v h) b159 (neg2 b104) (neg2 b100) (neg2 b193) (neg2 b51) (neg2 b6) (neg2 b76)
  have b154 : v 154 := u4x1 (d2467 v h) b152 (neg2 b150) b153
  have b179 : ¬ v 179 := u3x0 h.g8.c1138 (neg2 b150) b5
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b29 : ¬ v 29 := u9x6 (d2476 v h) (neg2 b154) b94 (neg2 b55) (neg2 b100) (neg2 b26) (neg2 b104) (neg2 b105) (neg2 b51)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  exact u3x3 h.g5.c680 (neg2 b109) (neg2 b86) b29

theorem d3533 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 3 ∨ ¬ v 31 ∨ ¬ v 60 ∨ ¬ v 91 ∨ ¬ v 100 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b36 : ¬ v 36 := u3x2 (d3152 v h) (neg2 b91) (neg2 b60)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b5 : v 5 := u10x0 (d3532 v h) b159 b3 (neg2 b60) b196 (neg2 b91) (neg2 b100) (neg2 b95) b191 (neg2 b86)
  have b7 : ¬ v 7 := u4x1 h.g0.c75 (neg2 b5) (neg2 b31) (neg2 b32)
  have b157 : ¬ v 157 := u3x0 h.g7.c983 (neg2 b51) b7
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b207 : ¬ v 207 := u3x0 h.g10.c1388 (neg2 b55) b8
  have b140 : ¬ v 140 := u5x0 (d3412 v h) b207 b36 b3 (neg2 b76)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b29 : v 29 := u3x2 h.g5.c680 (neg2 b109) (neg2 b86)
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  exact u4x4 h.g2.c317 (neg2 b22) (neg2 b24) (neg2 b29) (neg2 b31)

theorem d3534 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 154 ∨ v 143 ∨ ¬ v 60 ∨ ¬ v 91 ∨ ¬ v 95 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b192 : ¬ v 192 := u6x0 (d3531 v h) b5 b143 (neg2 b60) (neg2 b91) (neg2 b95)
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  exact u2x2 h.g8.c1226 (neg2 b193) b150

theorem d3535 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 91 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b80 : v 80 := u2x1 h.g5.c730 (neg2 b118)
  have b17 : v 17 := u3x2 h.g5.c733 (neg2 b118) (neg2 b77)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  exact u4x4 h.g2.c280 (neg2 b16) (neg2 b17) (neg2 b37) (neg2 b38)

theorem d3536 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 3 ∨ v 206 ∨ v 194 ∨ v 190 ∨ v 186 ∨ v 177 ∨ v 176 ∨ v 36 ∨ v 118 ∨ v 196 ∨ ¬ v 16 ∨ ¬ v 76 ∨ ¬ v 85 ∨ v 8 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b119 : ¬ v 119 := u3x0 h.g5.c741 (neg2 b85) b24
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b197 : ¬ v 197 := u3x0 h.g9.c1274 (neg2 b150) b24
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b207 : ¬ v 207 := u3x0 h.g10.c1388 (neg2 b55) b8
  have b140 : ¬ v 140 := u5x0 (d3412 v h) b207 b36 b3 (neg2 b76)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b188 : ¬ v 188 := u3x0 h.g8.c1175 (neg2 b105) b3
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b4 : v 4 := u3x2 h.g10.c1400 (neg2 b209) (neg2 b145)
  have b20 : v 20 := u3x2 h.g9.c1231 (neg2 b193) (neg2 b165)
  have b12 : v 12 := u3x2 h.g8.c1186 (neg2 b189) (neg2 b165)
  exact u4x4 h.g1.c136 (neg2 b4) (neg2 b12) (neg2 b16) (neg2 b20)

theorem d3537 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 60 ∨ ¬ v 91 ∨ ¬ v 100 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b36 : ¬ v 36 := u3x2 (d3152 v h) (neg2 b91) (neg2 b60)
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b118 : ¬ v 118 := u3x0 (d3535 v h) (neg2 b91) (neg2 b95)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b129 : ¬ v 129 := u3x0 (d3336 v h) (neg2 b100) b3
  have b24 : v 24 := u16x0 (d3536 v h) b3 b206 b194 b190 b186 b177 b176 b36 b118 b196 (neg2 b16) (neg2 b76) (neg2 b85) b8 b191
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b31 : ¬ v 31 := u9x2 (d3533 v h) (neg2 b24) b3 (neg2 b60) (neg2 b91) (neg2 b100) b8 b191 (neg2 b86)
  have b163 : ¬ v 163 := u3x0 h.g7.c1022 (neg2 b76) b10
  have b128 : ¬ v 128 := u3x0 h.g5.c794 (neg2 b76) b10
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b5 : v 5 := u7x0 (d3534 v h) b154 b143 (neg2 b60) (neg2 b91) (neg2 b95) b191
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b9 : ¬ v 9 := u4x1 h.g0.c55 (neg2 b5) (neg2 b24) (neg2 b26)
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b162 : ¬ v 162 := u3x0 h.g7.c1014 (neg2 b51) b9
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b195 : v 195 := u6x3 (d3425 v h) (neg2 b51) b201 b196 (neg2 b100) (neg2 b104)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b207 : ¬ v 207 := u3x0 h.g10.c1388 (neg2 b55) b8
  have b140 : ¬ v 140 := u5x0 (d3412 v h) b207 b36 b3 (neg2 b76)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b188 : ¬ v 188 := u3x0 h.g8.c1175 (neg2 b105) b3
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  exact u9x9 (d3057 v h) (neg2 b199) b208 b188 b10 b192 b31 (neg2 b16) (neg2 b76) (neg2 b51)

theorem d3538 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 85 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b30 : v 30 := u3x2 h.g5.c711 (neg2 b114) (neg2 b86)
  have b23 : v 23 := u3x2 h.g5.c710 (neg2 b114) (neg2 b85)
  exact u4x4 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d3539 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 29 ∨ ¬ v 31 ∨ ¬ v 51 ∨ ¬ v 91 ∨ ¬ v 100 ∨ ¬ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b128 : ¬ v 128 := u3x0 h.g5.c794 (neg2 b76) b10
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b114 : ¬ v 114 := u5x0 (d3538 v h) (neg2 b24) (neg2 b31) (neg2 b85) (neg2 b86)
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b160 : ¬ v 160 := u3x1 h.g8.c1185 (neg2 b189) b10
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b247 : ¬ v 247 := u6x4 (d3092 v h) b33 b128 b198 b201 (neg2 b86)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b80 : v 80 := u5x0 (d3214 v h) b247 (neg2 b86) (neg2 b51) b29
  have b162 : ¬ v 162 := u2x0 h.g7.c1013 (neg2 b56)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b39 : ¬ v 39 := u4x3 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b38)
  have b4 : ¬ v 4 := u4x0 h.g1.c196 (neg2 b6) (neg2 b37) (neg2 b38)
  have b87 : ¬ v 87 := u3x1 h.g4.c600 (neg2 b100) b39
  have b208 : v 208 := u11x1 (d3224 v h) (neg2 b76) b129 b164 b114 b162 b206 b198 b186 b10 b4
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  exact u2x2 (d3075 v h) b134 (neg2 b130)

theorem d3540 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 3 ∨ ¬ v 60 ∨ ¬ v 91 ∨ ¬ v 100 ∨ ¬ v 95 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b118 : ¬ v 118 := u3x0 (d3535 v h) (neg2 b91) (neg2 b95)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b24 : ¬ v 24 := u8x0 (d3539 v h) b29 (neg2 b31) (neg2 b51) (neg2 b91) (neg2 b100) (neg2 b95) (neg2 b86)
  have b154 : ¬ v 154 := u3x1 (d2370 v h) b24 (neg2 b95)
  have b119 : ¬ v 119 := u3x0 h.g5.c741 (neg2 b85) b24
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b5 : v 5 := u3x2 h.g6.c952 (neg2 b152) (neg2 b51)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b45 : ¬ v 45 := u4x3 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b43)
  have b81 : ¬ v 81 := u3x1 h.g4.c554 (neg2 b95) b45
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b30 : ¬ v 30 := u4x0 h.g3.c385 (neg2 b31) (neg2 b37) (neg2 b38)
  have b2 : ¬ v 2 := u4x0 h.g0.c91 (neg2 b5) (neg2 b37) (neg2 b38)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b110 : ¬ v 110 := u3x1 h.g8.c1130 (neg2 b178) b2
  have b147 : ¬ v 147 := u3x0 h.g6.c921 (neg2 b51) b2
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  exact u2x2 h.g8.c1181 (neg2 b189) b145

theorem d3542 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 43 ∨ ¬ v 32 ∨ ¬ v 100 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b29 : v 29 := u3x2 h.g6.c908 (neg2 b144) (neg2 b86)
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  exact u4x4 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b43) (neg2 b46)

theorem d3543 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 91 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  exact u4x4 h.g0.c91 (neg2 b2) (neg2 b5) (neg2 b37) (neg2 b38)

theorem d3544 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 150 ∨ v 31 ∨ ¬ v 51 ∨ ¬ v 100 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b33 : v 33 := u6x1 (d3053 v h) (neg2 b150) b31 b80 (neg2 b86) (neg2 b51)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b26) (neg2 b29) (neg2 b33)
  exact u3x3 h.g5.c679 (neg2 b109) (neg2 b85) b22

theorem d3545 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 178 ∨ ¬ v 43 ∨ ¬ v 150 ∨ v 31 ∨ ¬ v 51 ∨ ¬ v 91 ∨ ¬ v 100 ∨ ¬ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b5 : v 5 := u3x2 h.g6.c952 (neg2 b152) (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b43)
  have b88 : ¬ v 88 := u3x1 h.g4.c601 (neg2 b100) b46
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b80 : v 80 := u8x0 (d3544 v h) (neg2 b29) (neg2 b105) (neg2 b150) b31 (neg2 b51) (neg2 b100) (neg2 b86)
  have b2 : ¬ v 2 := u5x1 (d3543 v h) (neg2 b80) (neg2 b5) (neg2 b91) (neg2 b95)
  have b110 : ¬ v 110 := u3x1 h.g8.c1130 (neg2 b178) b2
  have b147 : ¬ v 147 := u3x0 h.g6.c921 (neg2 b51) b2
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  exact u2x2 h.g8.c1181 (neg2 b189) b145

theorem d3546 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 91 ∨ ¬ v 100 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b118 : ¬ v 118 := u3x0 (d3535 v h) (neg2 b91) (neg2 b95)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b3 : v 3 := u7x0 (d3537 v h) (neg2 b60) (neg2 b91) (neg2 b100) b8 b191 (neg2 b86)
  have b31 : ¬ v 31 := u8x0 (d3540 v h) (neg2 b3) (neg2 b60) (neg2 b91) (neg2 b100) (neg2 b95) b191 (neg2 b86)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b201 : ¬ v 201 := u3x0 h.g9.c1319 (neg2 b150) b31
  have b249 : ¬ v 249 := u3x0 h.g12.c1781 (neg2 b150) b31
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b195 : v 195 := u6x3 (d3425 v h) (neg2 b51) b201 b196 (neg2 b100) (neg2 b104)
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b45 : ¬ v 45 := u4x3 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b43)
  have b81 : ¬ v 81 := u3x1 h.g4.c554 (neg2 b95) b45
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b144 : ¬ v 144 := u5x0 (d3542 v h) (neg2 b43) (neg2 b32) (neg2 b100) (neg2 b86)
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b29 : ¬ v 29 := u10x0 (d3545 v h) (neg2 b178) (neg2 b43) (neg2 b150) b31 (neg2 b51) (neg2 b91) (neg2 b100) (neg2 b95) (neg2 b86)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b35 : v 35 := u3x2 h.g9.c1308 (neg2 b199) (neg2 b58)
  have b28 : v 28 := u3x2 h.g9.c1263 (neg2 b195) (neg2 b58)
  have b33 : v 33 := u3x2 h.g12.c1769 (neg2 b247) (neg2 b56)
  exact u4x4 h.g3.c335 (neg2 b26) (neg2 b28) (neg2 b33) (neg2 b35)

theorem d3548 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 188 ∨ ¬ v 31 ∨ v 244 ∨ v 173 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 91 ∨ ¬ v 100 ∨ ¬ v 95 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b118 : ¬ v 118 := u3x0 (d3535 v h) (neg2 b91) (neg2 b95)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b189 : ¬ v 189 := u4x2 h.g13.c2001 (neg2 b91) (neg2 b95) (neg2 b192)
  have b119 : v 119 := u3x1 (d3072 v h) (neg2 b115) b118
  have b186 : v 186 := u4x0 h.g8.c1151 b187 b188 b189
  have b24 : v 24 := u3x2 h.g5.c741 (neg2 b119) (neg2 b85)
  have b180 : v 180 := u2x1 h.g8.c1152 (neg2 b186)
  have b74 : ¬ v 74 := u2x1 h.g8.c1159 (neg2 b186)
  have b182 : ¬ v 182 := u3x1 h.g8.c1162 (neg2 b186) b8
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b55 : v 55 := u2x1 h.g9.c1233 b182
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b242 : ¬ v 242 := u3x0 h.g12.c1721 (neg2 b180) b23
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  exact u2x2 h.g12.c1741 (neg2 b245) b170

theorem d3550 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ v 23 ∨ v 33 ∨ v 30 ∨ v 128 ∨ v 248 ∨ v 113 ∨ v 148 ∨ ¬ v 85 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b186 : ¬ v 186 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b147 : v 147 := u7x5 (d3362 v h) b23 b187 (neg2 b85) b113 b148 b186
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b74 : v 74 := u2x1 h.g6.c919 (neg2 b147)
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b249 : ¬ v 249 := u3x0 h.g12.c1780 (neg2 b145) b30
  have b198 : ¬ v 198 := u2x0 h.g9.c1294 (neg2 b74)
  have b246 : ¬ v 246 := u2x0 h.g12.c1756 (neg2 b74)
  have b247 : ¬ v 247 := u6x4 (d3092 v h) b33 b128 b198 b201 (neg2 b86)
  exact u5x5 h.g12.c1748 (neg2 b86) b246 b247 b248 b249

theorem d3551 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 31 ∨ v 128 ∨ v 248 ∨ v 244 ∨ v 173 ∨ ¬ v 5 ∨ ¬ v 2 ∨ v 113 ∨ v 148 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 85 ∨ v 8 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b186 : v 186 := u10x0 (d3550 v h) b23 b33 b30 b128 b248 b113 b148 (neg2 b85) (neg2 b86)
  have b180 : v 180 := u2x1 h.g8.c1152 (neg2 b186)
  have b74 : ¬ v 74 := u2x1 h.g8.c1159 (neg2 b186)
  have b182 : ¬ v 182 := u3x1 h.g8.c1162 (neg2 b186) b8
  have b242 : ¬ v 242 := u3x0 h.g12.c1721 (neg2 b180) b23
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b55 : v 55 := u2x1 h.g9.c1233 b182
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  exact u5x5 h.g11.c1711 (neg2 b85) b242 b243 b244 b245

theorem d3552 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 31 ∨ ¬ v 91 ∨ ¬ v 100 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b60 : ¬ v 60 := u6x0 (d3546 v h) (neg2 b91) (neg2 b100) b8 b191 (neg2 b86)
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b173 : ¬ v 173 := u5x0 (d2996 v h) (neg2 b3) (neg2 b15) (neg2 b76) (neg2 b77)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b80 : ¬ v 80 := u5x0 (d3543 v h) (neg2 b2) (neg2 b5) (neg2 b91) (neg2 b95)
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b24 : ¬ v 24 := u15x0 (d3551 v h) (neg2 b31) b128 b248 b244 b173 (neg2 b5) (neg2 b2) b113 b148 (neg2 b26) (neg2 b32) (neg2 b85) b8 (neg2 b86)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b192 : ¬ v 192 := u11x0 (d3548 v h) b188 (neg2 b31) b244 b173 (neg2 b5) (neg2 b2) (neg2 b91) (neg2 b100) (neg2 b95) b8
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b190 : ¬ v 190 := u4x3 h.g13.c1998 (neg2 b91) (neg2 b95) (neg2 b189)
  have b155 : ¬ v 155 := u3x1 h.g8.c1184 (neg2 b189) b8
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b249 : ¬ v 249 := u3x0 h.g12.c1780 (neg2 b145) b30
  have b147 : v 147 := u4x3 (d2466 v h) b148 (neg2 b145) b149
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b74 : v 74 := u2x1 h.g6.c919 (neg2 b147)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b194 : ¬ v 194 := u2x0 h.g9.c1249 (neg2 b74)
  have b198 : ¬ v 198 := u2x0 h.g9.c1294 (neg2 b74)
  have b242 : ¬ v 242 := u2x0 h.g12.c1719 (neg2 b74)
  have b246 : ¬ v 246 := u2x0 h.g12.c1756 (neg2 b74)
  have b245 : ¬ v 245 := u3x0 h.g12.c1744 (neg2 b150) b24
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b33 : v 33 := u6x0 (d3092 v h) b128 b198 b201 (neg2 b247) (neg2 b86)
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  exact u4x4 h.g3.c331 (neg2 b25) (neg2 b26) (neg2 b32) (neg2 b33)

theorem d3553 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 91 ∨ ¬ v 100 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b60 : ¬ v 60 := u6x0 (d3546 v h) (neg2 b91) (neg2 b100) b8 b191 (neg2 b86)
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b80 : ¬ v 80 := u5x0 (d3543 v h) (neg2 b2) (neg2 b5) (neg2 b91) (neg2 b95)
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b173 : ¬ v 173 := u5x0 (d2996 v h) (neg2 b3) (neg2 b15) (neg2 b76) (neg2 b77)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b24 : ¬ v 24 := u15x0 (d3551 v h) (neg2 b31) b128 b248 b244 b173 (neg2 b5) (neg2 b2) b113 b148 (neg2 b26) (neg2 b32) (neg2 b85) b8 (neg2 b86)
  have b154 : ¬ v 154 := u3x1 (d2370 v h) b24 (neg2 b95)
  have b119 : ¬ v 119 := u3x0 h.g5.c741 (neg2 b85) b24
  have b189 : ¬ v 189 := u7x0 (d3552 v h) (neg2 b31) (neg2 b91) (neg2 b100) b8 b191 (neg2 b86)
  have b186 : v 186 := u4x0 h.g8.c1151 b187 b188 b189
  have b180 : v 180 := u2x1 h.g8.c1152 (neg2 b186)
  have b74 : ¬ v 74 := u2x1 h.g8.c1159 (neg2 b186)
  have b179 : ¬ v 179 := u4x2 h.g13.c1878 (neg2 b61) (neg2 b91) (neg2 b186)
  have b177 : ¬ v 177 := u4x2 h.g13.c1876 (neg2 b61) (neg2 b91) (neg2 b186)
  have b182 : ¬ v 182 := u3x1 h.g8.c1162 (neg2 b186) b8
  have b246 : ¬ v 246 := u3x0 h.g12.c1758 (neg2 b180) b30
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b176 : v 176 := u4x0 h.g7.c1106 b177 b178 b179
  have b55 : v 55 := u2x1 h.g9.c1233 b182
  have b190 : v 190 := u7x6 (d3105 v h) b191 b152 b154 (neg2 b77) b17 b119
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b181 : v 181 := u2x1 h.g8.c1197 (neg2 b190)
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b242 : ¬ v 242 := u3x0 h.g12.c1722 (neg2 b181) b24
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  have b33 : ¬ v 33 := u4x3 h.g3.c331 (neg2 b25) (neg2 b26) (neg2 b32)
  have b56 : ¬ v 56 := u3x1 h.g12.c1769 (neg2 b247) b33
  have b183 : v 183 := u2x0 h.g9.c1278 b56
  have b19 : v 19 := u3x2 h.g8.c1208 (neg2 b190) (neg2 b183)
  have b9 : v 9 := u3x2 h.g8.c1118 (neg2 b176) (neg2 b183)
  exact u4x4 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b16) (neg2 b19)

theorem d3554 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ v 23 ∨ v 10 ∨ v 31 ∨ v 128 ∨ v 248 ∨ v 244 ∨ v 17 ∨ v 196 ∨ ¬ v 91 ∨ ¬ v 100 ∨ ¬ v 95 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b186 : ¬ v 186 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b114 : ¬ v 114 := u3x0 h.g5.c710 (neg2 b85) b23
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b147 : v 147 := u7x5 (d3362 v h) b23 b187 (neg2 b85) b113 b148 b186
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b190 : ¬ v 190 := u4x3 h.g13.c1998 (neg2 b91) (neg2 b95) (neg2 b189)
  have b160 : ¬ v 160 := u3x1 h.g8.c1185 (neg2 b189) b10
  have b74 : v 74 := u2x1 h.g6.c919 (neg2 b147)
  have b197 : ¬ v 197 := u3x0 h.g9.c1273 (neg2 b145) b23
  have b245 : ¬ v 245 := u3x0 h.g12.c1743 (neg2 b145) b23
  have b247 : v 247 := u8x2 (d3426 v h) b191 b248 b17 b31 b190 (neg2 b77) (neg2 b86)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b194 : ¬ v 194 := u2x0 h.g9.c1249 (neg2 b74)
  have b198 : ¬ v 198 := u2x0 h.g9.c1294 (neg2 b74)
  have b242 : ¬ v 242 := u2x0 h.g12.c1719 (neg2 b74)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b33 : v 33 := u6x0 (d3092 v h) b128 b198 b201 (neg2 b247) (neg2 b86)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  exact u4x4 h.g3.c331 (neg2 b25) (neg2 b26) (neg2 b32) (neg2 b33)

theorem d3555 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 91 ∨ ¬ v 100 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b31 : ¬ v 31 := u6x0 (d3553 v h) (neg2 b91) (neg2 b100) b8 b191 (neg2 b86)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b60 : ¬ v 60 := u6x0 (d3546 v h) (neg2 b91) (neg2 b100) b8 b191 (neg2 b86)
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b80 : ¬ v 80 := u5x0 (d3543 v h) (neg2 b2) (neg2 b5) (neg2 b91) (neg2 b95)
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b173 : ¬ v 173 := u5x0 (d2996 v h) (neg2 b3) (neg2 b15) (neg2 b76) (neg2 b77)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b186 : v 186 := u14x0 (d3554 v h) b23 b10 b31 b128 b248 b244 b17 b196 (neg2 b91) (neg2 b100) (neg2 b95) b191 (neg2 b86)
  have b180 : v 180 := u2x1 h.g8.c1152 (neg2 b186)
  have b74 : ¬ v 74 := u2x1 h.g8.c1159 (neg2 b186)
  have b182 : ¬ v 182 := u3x1 h.g8.c1162 (neg2 b186) b8
  have b183 : ¬ v 183 := u3x1 h.g8.c1163 (neg2 b186) b10
  have b242 : ¬ v 242 := u3x0 h.g12.c1721 (neg2 b180) b23
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b55 : v 55 := u2x1 h.g9.c1233 b182
  have b56 : v 56 := u2x1 h.g9.c1278 b183
  have b190 : v 190 := u7x6 (d3105 v h) b191 b152 b154 (neg2 b77) b17 b119
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b181 : v 181 := u2x1 h.g8.c1197 (neg2 b190)
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b246 : ¬ v 246 := u3x0 h.g12.c1759 (neg2 b181) b31
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  have b33 : v 33 := u3x2 h.g12.c1769 (neg2 b247) (neg2 b56)
  exact u4x4 h.g3.c331 (neg2 b25) (neg2 b26) (neg2 b32) (neg2 b33)

theorem d3556 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ v 33 ∨ v 192 ∨ v 31 ∨ v 128 ∨ v 248 ∨ v 17 ∨ ¬ v 77 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b190 : ¬ v 190 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b152 : v 152 := u7x1 (d3105 v h) b191 b154 (neg2 b77) b17 b119 b190
  have b247 : v 247 := u8x2 (d3426 v h) b191 b248 b17 b31 b190 (neg2 b77) (neg2 b86)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b201 : ¬ v 201 := u3x0 h.g9.c1319 (neg2 b150) b31
  have b198 : ¬ v 198 := u2x0 h.g9.c1294 (neg2 b74)
  exact u6x6 (d3092 v h) b33 b128 b198 b201 (neg2 b247) (neg2 b86)

theorem d3557 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 186 ∨ ¬ v 91 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b190 : v 190 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b188 : ¬ v 188 := u4x2 h.g13.c1997 (neg2 b91) (neg2 b95) (neg2 b190)
  have b189 : ¬ v 189 := u4x2 h.g13.c1998 (neg2 b91) (neg2 b95) (neg2 b190)
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d3558 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ v 24 ∨ v 192 ∨ v 31 ∨ v 128 ∨ v 248 ∨ v 244 ∨ v 17 ∨ v 196 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 77 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b190 : ¬ v 190 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b152 : v 152 := u7x1 (d3105 v h) b191 b154 (neg2 b77) b17 b119 b190
  have b33 : v 33 := u10x1 (d3556 v h) b190 b192 b31 b128 b248 b17 (neg2 b77) b191 (neg2 b86)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b25 : ¬ v 25 := u4x0 h.g3.c331 (neg2 b26) (neg2 b32) (neg2 b33)
  have b197 : ¬ v 197 := u3x0 h.g9.c1274 (neg2 b150) b24
  have b245 : ¬ v 245 := u3x0 h.g12.c1744 (neg2 b150) b24
  have b194 : ¬ v 194 := u2x0 h.g9.c1249 (neg2 b74)
  have b242 : ¬ v 242 := u2x0 h.g12.c1719 (neg2 b74)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  exact u3x3 h.g12.c1731 (neg2 b243) (neg2 b55) b25

theorem d3559 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 100 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b118 : ¬ v 118 := u3x0 (d3535 v h) (neg2 b91) (neg2 b95)
  have b60 : ¬ v 60 := u6x0 (d3546 v h) (neg2 b91) (neg2 b100) b8 b191 (neg2 b86)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b173 : ¬ v 173 := u5x0 (d2996 v h) (neg2 b3) (neg2 b15) (neg2 b76) (neg2 b77)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b80 : ¬ v 80 := u5x0 (d3543 v h) (neg2 b2) (neg2 b5) (neg2 b91) (neg2 b95)
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b31 : ¬ v 31 := u6x0 (d3553 v h) (neg2 b91) (neg2 b100) b8 b191 (neg2 b86)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b24 : ¬ v 24 := u6x0 (d3555 v h) (neg2 b91) (neg2 b100) b8 b191 (neg2 b86)
  have b190 : v 190 := u15x0 (d3558 v h) b24 b192 b31 b128 b248 b244 b17 b196 (neg2 b26) (neg2 b32) (neg2 b85) (neg2 b77) b191 (neg2 b86)
  have b181 : v 181 := u2x1 h.g8.c1197 (neg2 b190)
  have b74 : ¬ v 74 := u2x1 h.g8.c1204 (neg2 b190)
  have b179 : ¬ v 179 := u4x2 h.g13.c1908 (neg2 b61) (neg2 b95) (neg2 b190)
  have b177 : ¬ v 177 := u4x2 h.g13.c1906 (neg2 b61) (neg2 b95) (neg2 b190)
  have b178 : ¬ v 178 := u4x2 h.g13.c1907 (neg2 b61) (neg2 b95) (neg2 b190)
  have b186 : v 186 := u4x1 (d3557 v h) (neg2 b190) (neg2 b91) (neg2 b95)
  have b246 : ¬ v 246 := u3x0 h.g12.c1759 (neg2 b181) b31
  have b242 : ¬ v 242 := u3x0 h.g12.c1722 (neg2 b181) b24
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b176 : v 176 := u4x0 h.g7.c1106 b177 b178 b179
  have b182 : ¬ v 182 := u3x1 h.g8.c1162 (neg2 b186) b8
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b55 : v 55 := u2x1 h.g9.c1233 b182
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  have b33 : ¬ v 33 := u4x3 h.g3.c331 (neg2 b25) (neg2 b26) (neg2 b32)
  have b56 : ¬ v 56 := u3x1 h.g12.c1769 (neg2 b247) b33
  have b183 : v 183 := u2x0 h.g9.c1278 b56
  have b19 : v 19 := u3x2 h.g8.c1208 (neg2 b190) (neg2 b183)
  have b9 : v 9 := u3x2 h.g8.c1118 (neg2 b176) (neg2 b183)
  exact u4x4 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b16) (neg2 b19)

theorem d3560 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 197 ∨ ¬ v 145 ∨ ¬ v 192 ∨ ¬ v 31 ∨ ¬ v 51 ∨ v 222 ∨ v 194 ∨ ¬ v 100 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b119 : ¬ v 119 := u5x0 (d2388 v h) (neg2 b85) (neg2 b38) (neg2 b26) (neg2 b104)
  have b39 : ¬ v 39 := u4x3 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b38)
  have b118 : v 118 := u3x2 (d3072 v h) (neg2 b115) b119
  have b87 : ¬ v 87 := u3x1 h.g4.c600 (neg2 b100) b39
  have b17 : v 17 := u3x2 h.g5.c733 (neg2 b118) (neg2 b77)
  have b18 : ¬ v 18 := u4x1 h.g2.c264 (neg2 b17) (neg2 b31) (neg2 b32)
  have b120 : ¬ v 120 := u3x1 h.g8.c1222 (neg2 b192) b18
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b223 : ¬ v 223 := u3x0 h.g11.c1536 (neg2 b55) b39
  have b211 : ¬ v 211 := u3x0 h.g10.c1425 (neg2 b55) b18
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  have b16 : v 16 := u5x4 (d3213 v h) b87 b211 (neg2 b77) (neg2 b51)
  have b37 : v 37 := u3x2 h.g11.c1549 (neg2 b225) (neg2 b145)
  exact u4x4 h.g2.c280 (neg2 b16) (neg2 b17) (neg2 b37) (neg2 b38)

theorem d3561 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 6 ∨ ¬ v 24 ∨ v 5 ∨ ¬ v 31 ∨ ¬ v 51 ∨ v 222 ∨ v 198 ∨ v 194 ∨ v 186 ∨ v 176 ∨ ¬ v 100 ∨ ¬ v 95 ∨ v 8 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b188 : ¬ v 188 := u3x0 h.g8.c1176 (neg2 b115) b6
  have b178 : ¬ v 178 := u3x0 h.g8.c1131 (neg2 b115) b5
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b155 : ¬ v 155 := u3x1 h.g8.c1184 (neg2 b189) b8
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b80 : ¬ v 80 := u10x0 (d3560 v h) b197 (neg2 b145) (neg2 b192) (neg2 b31) (neg2 b51) b222 b194 (neg2 b100) (neg2 b95)
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b23 : v 23 := u7x0 (d3098 v h) b25 b196 b244 (neg2 b85) b113 (neg2 b51)
  have b22 : v 22 := u7x3 (d2486 v h) (neg2 b140) b244 b196 b25 (neg2 b85) (neg2 b51)
  have b30 : ¬ v 30 := u4x2 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b31)
  have b29 : ¬ v 29 := u4x2 h.g2.c317 (neg2 b22) (neg2 b24) (neg2 b31)
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b247 : v 247 := u5x1 (d3214 v h) b80 (neg2 b86) (neg2 b51) b29
  exact u6x6 (d3092 v h) b33 b128 b198 b201 (neg2 b247) (neg2 b86)

theorem d3562 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 24 ∨ v 5 ∨ ¬ v 31 ∨ ¬ v 100 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b114 : ¬ v 114 := u5x0 (d3538 v h) (neg2 b24) (neg2 b31) (neg2 b85) (neg2 b86)
  have b91 : ¬ v 91 := u5x0 (d3559 v h) (neg2 b100) b8 b191 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b157 : ¬ v 157 := u3x0 h.g7.c984 (neg2 b69) b8
  have b242 : ¬ v 242 := u2x0 h.g11.c1714 (neg2 b69)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b192 : ¬ v 192 := u15x0 (d3561 v h) b6 (neg2 b24) b5 (neg2 b31) (neg2 b51) b222 b198 b194 b186 b176 (neg2 b100) (neg2 b95) b8 (neg2 b86)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b189 : ¬ v 189 := u3x0 h.g8.c1183 (neg2 b150) b6
  have b179 : ¬ v 179 := u3x0 h.g8.c1138 (neg2 b150) b5
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b120 : ¬ v 120 := u3x1 h.g8.c1177 (neg2 b188) b8
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b113 : v 113 := u3x2 (d3071 v h) (neg2 b110) b114
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b80 : v 80 := u2x1 h.g5.c699 (neg2 b113)
  have b16 : v 16 := u3x2 h.g5.c702 (neg2 b113) (neg2 b77)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b39 : ¬ v 39 := u4x3 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b38)
  have b158 : ¬ v 158 := u3x0 h.g7.c995 (neg2 b80) b39
  have b87 : ¬ v 87 := u3x1 h.g4.c600 (neg2 b100) b39
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b15 : v 15 := u3x2 h.g5.c671 (neg2 b108) (neg2 b77)
  have b81 : ¬ v 81 := u5x0 (d3502 v h) (neg2 b113) (neg2 b108) (neg2 b15) (neg2 b16)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b170 : ¬ v 170 := u5x0 (d2253 v h) b173 (neg2 b16) (neg2 b193) (neg2 b90)
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b22 : v 22 := u3x2 h.g12.c1735 (neg2 b244) (neg2 b105)
  have b23 : v 23 := u3x2 h.g12.c1736 (neg2 b244) (neg2 b110)
  exact u4x4 h.g2.c232 (neg2 b15) (neg2 b16) (neg2 b22) (neg2 b23)

theorem d3563 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 22 ∨ v 29 ∨ v 33 ∨ v 5 ∨ ¬ v 31 ∨ ¬ v 90 ∨ ¬ v 100 ∨ ¬ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b178 : ¬ v 178 := u3x0 h.g8.c1131 (neg2 b115) b5
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b80 : ¬ v 80 := u10x0 (d3560 v h) b197 (neg2 b145) (neg2 b192) (neg2 b31) (neg2 b51) b222 b194 (neg2 b100) (neg2 b95)
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b247 : v 247 := u5x1 (d3214 v h) b80 (neg2 b86) (neg2 b51) b29
  exact u6x6 (d3092 v h) b33 b128 b198 b201 (neg2 b247) (neg2 b86)

theorem d3564 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 5 ∨ ¬ v 31 ∨ ¬ v 100 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b91 : ¬ v 91 := u5x0 (d3559 v h) (neg2 b100) b8 b191 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b246 : ¬ v 246 := u2x0 h.g12.c1751 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 h.g11.c1714 (neg2 b69)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b6 : v 6 := u8x0 (d3562 v h) (neg2 b24) b5 (neg2 b31) (neg2 b100) b8 b191 (neg2 b86)
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b162 : ¬ v 162 := u3x0 h.g7.c1015 (neg2 b69) b10
  have b192 : ¬ v 192 := u10x0 (d3563 v h) b22 b29 b33 b5 (neg2 b31) (neg2 b90) (neg2 b100) (neg2 b95) (neg2 b86)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b179 : ¬ v 179 := u3x0 h.g8.c1138 (neg2 b150) b5
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b199 : ¬ v 199 := u14x0 (d3260 v h) (neg2 b80) b244 b248 b25 b33 (neg2 b24) (neg2 b100) (neg2 b31) b246 b242 b222 b194 (neg2 b104)
  have b40 : ¬ v 40 := u4x3 h.g3.c349 (neg2 b24) (neg2 b26) (neg2 b38)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b163 : ¬ v 163 := u3x0 h.g7.c1026 (neg2 b80) b40
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  exact u4x4 (d2469 v h) (neg2 b160) b162 b163 b164

theorem d3565 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 6 ∨ v 119 ∨ ¬ v 31 ∨ ¬ v 51 ∨ v 222 ∨ v 194 ∨ v 186 ∨ ¬ v 100 ∨ ¬ v 95 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b188 : ¬ v 188 := u3x0 h.g8.c1176 (neg2 b115) b6
  have b118 : v 118 := u3x2 (d3072 v h) (neg2 b115) b119
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b80 : v 80 := u2x1 h.g5.c730 (neg2 b118)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b155 : ¬ v 155 := u3x1 h.g8.c1184 (neg2 b189) b8
  have b197 : v 197 := u10x1 (d3560 v h) (neg2 b80) (neg2 b145) (neg2 b192) (neg2 b31) (neg2 b51) b222 b194 (neg2 b100) (neg2 b95)
  exact u2x2 h.g9.c1271 (neg2 b197) b155

theorem d3566 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 5 ∨ ¬ v 31 ∨ ¬ v 100 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b91 : ¬ v 91 := u5x0 (d3559 v h) (neg2 b100) b8 b191 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b24 : ¬ v 24 := u7x0 (d3564 v h) b5 (neg2 b31) (neg2 b100) b8 b191 (neg2 b86)
  have b154 : ¬ v 154 := u3x1 (d2370 v h) b24 (neg2 b95)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b119 : ¬ v 119 := u3x0 h.g5.c741 (neg2 b85) b24
  have b17 : v 17 := u7x4 (d3105 v h) b191 b152 b154 (neg2 b77) b119 b190
  have b18 : ¬ v 18 := u4x1 h.g2.c264 (neg2 b17) (neg2 b31) (neg2 b32)
  have b123 : ¬ v 123 := u3x0 h.g5.c764 (neg2 b77) b18
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b226 : ¬ v 226 := u2x0 h.g11.c1557 (neg2 b69)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b192 : ¬ v 192 := u11x0 (d3565 v h) b6 b119 (neg2 b31) (neg2 b51) b222 b194 b186 (neg2 b100) (neg2 b95) b8
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b189 : ¬ v 189 := u3x0 h.g8.c1183 (neg2 b150) b6
  have b197 : ¬ v 197 := u3x0 h.g9.c1274 (neg2 b150) b24
  have b179 : ¬ v 179 := u3x0 h.g8.c1138 (neg2 b150) b5
  have b153 : v 153 := u4x3 (d2467 v h) b152 b154 (neg2 b150)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b81 : v 81 := u2x1 h.g6.c958 (neg2 b153)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b46 : ¬ v 46 := u4x3 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b45)
  have b227 : ¬ v 227 := u3x0 h.g11.c1574 (neg2 b55) b46
  have b228 : v 228 := u4x1 (d2473 v h) b227 b226 (neg2 b81)
  have b130 : v 130 := u2x1 h.g11.c1577 (neg2 b228)
  have b43 : v 43 := u3x2 h.g11.c1578 (neg2 b228) (neg2 b105)
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b12 : v 12 := u3x2 h.g8.c1179 (neg2 b188) (neg2 b130)
  have b15 : ¬ v 15 := u4x0 h.g2.c296 (neg2 b17) (neg2 b43) (neg2 b45)
  have b109 : ¬ v 109 := u5x3 (d2319 v h) (neg2 b86) (neg2 b12) (neg2 b134) (neg2 b3)
  exact u5x5 (d2869 v h) (neg2 b95) b15 (neg2 b153) b109 (neg2 b105)

theorem d3567 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 31 ∨ ¬ v 100 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b91 : ¬ v 91 := u5x0 (d3559 v h) (neg2 b100) b8 b191 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b24 : ¬ v 24 := u7x0 (d3564 v h) b5 (neg2 b31) (neg2 b100) b8 b191 (neg2 b86)
  have b154 : ¬ v 154 := u3x1 (d2370 v h) b24 (neg2 b95)
  have b119 : ¬ v 119 := u3x0 h.g5.c741 (neg2 b85) b24
  have b17 : v 17 := u7x4 (d3105 v h) b191 b152 b154 (neg2 b77) b119 b190
  have b6 : v 6 := u7x0 (d3566 v h) b5 (neg2 b31) (neg2 b100) b8 b191 (neg2 b86)
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b15 : ¬ v 15 := u4x2 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b17)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  exact u7x7 (d2270 v h) (neg2 b90) b143 b108 b109 b144 (neg2 b60) b176

theorem d3569 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ v 162 ∨ v 23 ∨ ¬ v 24 ∨ v 114 ∨ v 30 ∨ ¬ v 31 ∨ v 246 ∨ v 242 ∨ v 222 ∨ v 198 ∨ v 194 ∨ ¬ v 100 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b248 : ¬ v 248 := u3x0 h.g12.c1773 (neg2 b110) b30
  have b200 : ¬ v 200 := u3x0 h.g9.c1311 (neg2 b110) b30
  have b113 : v 113 := u3x2 (d3071 v h) (neg2 b110) b114
  have b244 : ¬ v 244 := u3x0 h.g12.c1736 (neg2 b110) b23
  have b80 : v 80 := u2x1 h.g5.c699 (neg2 b113)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b199 : ¬ v 199 := u14x0 (d3260 v h) (neg2 b80) b244 b248 b25 b33 (neg2 b24) (neg2 b100) (neg2 b31) b246 b242 b222 b194 (neg2 b104)
  have b40 : ¬ v 40 := u4x3 h.g3.c349 (neg2 b24) (neg2 b26) (neg2 b38)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b163 : ¬ v 163 := u3x0 h.g7.c1026 (neg2 b80) b40
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  exact u4x4 (d2469 v h) (neg2 b160) b162 b163 b164

theorem d3570 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 5 ∨ ¬ v 31 ∨ ¬ v 90 ∨ ¬ v 100 ∨ ¬ v 95 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b246 : ¬ v 246 := u2x0 h.g12.c1751 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 h.g11.c1714 (neg2 b69)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b9 : ¬ v 9 := u4x1 h.g0.c55 (neg2 b5) (neg2 b24) (neg2 b26)
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b162 : ¬ v 162 := u3x0 h.g7.c1014 (neg2 b51) b9
  have b110 : ¬ v 110 := u14x0 (d3569 v h) b162 b23 (neg2 b24) b114 b30 (neg2 b31) b246 b242 b222 b198 b194 (neg2 b100) (neg2 b95)
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b249 : ¬ v 249 := u3x0 h.g12.c1780 (neg2 b145) b30
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b74 : ¬ v 74 := u5x2 (d2324 v h) (neg2 b77) (neg2 b148) (neg2 b104) (neg2 b90)
  have b16 : v 16 := u3x2 h.g6.c930 (neg2 b148) (neg2 b77)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b17 : ¬ v 17 := u4x3 h.g0.c28 (neg2 b2) (neg2 b5) (neg2 b16)
  have b46 : ¬ v 46 := u4x3 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b45)
  have b47 : ¬ v 47 := u4x3 h.g3.c370 (neg2 b24) (neg2 b26) (neg2 b45)
  have b88 : ¬ v 88 := u3x1 h.g4.c601 (neg2 b100) b46
  have b128 : ¬ v 128 := u3x0 h.g6.c798 (neg2 b81) b47
  have b154 : ¬ v 154 := u2x0 h.g7.c965 b88
  have b247 : ¬ v 247 := u6x4 (d3092 v h) b33 b128 b198 b201 (neg2 b86)
  have b119 : v 119 := u7x5 (d3105 v h) b191 b152 b154 (neg2 b77) b17 b190
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b38 : ¬ v 38 := u5x2 (d2388 v h) (neg2 b119) (neg2 b85) (neg2 b26) (neg2 b104)
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b80 : ¬ v 80 := u3x1 h.g4.c553 (neg2 b95) b38
  have b138 : v 138 := u2x1 (d3076 v h) (neg2 b135)
  exact u2x2 h.g6.c855 (neg2 b138) b80

theorem d3571 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 5 ∨ ¬ v 31 ∨ ¬ v 90 ∨ ¬ v 100 ∨ ¬ v 95 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : ¬ v 24 := u8x0 (d3570 v h) (neg2 b5) (neg2 b31) (neg2 b90) (neg2 b100) (neg2 b95) b191 (neg2 b86)
  have b119 : ¬ v 119 := u3x0 h.g5.c741 (neg2 b85) b24
  have b154 : ¬ v 154 := u3x1 (d2370 v h) b24 (neg2 b95)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b39 : ¬ v 39 := u4x3 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b38)
  have b37 : ¬ v 37 := u4x2 h.g0.c91 (neg2 b2) (neg2 b5) (neg2 b38)
  have b87 : ¬ v 87 := u3x1 h.g4.c600 (neg2 b100) b39
  have b148 : ¬ v 148 := u3x0 h.g6.c933 (neg2 b80) b37
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b113 : v 113 := u6x2 (d3280 v h) b30 b148 (neg2 b86) (neg2 b90) b186
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b16 : v 16 := u3x2 h.g5.c702 (neg2 b113) (neg2 b77)
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b17 : ¬ v 17 := u4x3 h.g0.c28 (neg2 b2) (neg2 b5) (neg2 b16)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b152 : v 152 := u7x1 (d3105 v h) b191 b154 (neg2 b77) b17 b119 b190
  have b179 : ¬ v 179 := u4x2 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b188)
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b44 : v 44 := u3x2 h.g4.c507 (neg2 b90) (neg2 b74)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b15 : ¬ v 15 := u4x0 h.g2.c295 (neg2 b16) (neg2 b43) (neg2 b44)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  exact u3x3 h.g5.c671 (neg2 b108) (neg2 b77) b15

theorem d3572 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 100 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b91 : ¬ v 91 := u5x0 (d3559 v h) (neg2 b100) b8 b191 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b5 : v 5 := u6x0 (d3567 v h) (neg2 b31) (neg2 b100) b8 b191 (neg2 b86)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b24 : ¬ v 24 := u8x0 (d3570 v h) (neg2 b5) (neg2 b31) (neg2 b90) (neg2 b100) (neg2 b95) b191 (neg2 b86)
  have b154 : ¬ v 154 := u3x1 (d2370 v h) b24 (neg2 b95)
  have b119 : ¬ v 119 := u3x0 h.g5.c741 (neg2 b85) b24
  have b80 : ¬ v 80 := u8x0 (d3571 v h) (neg2 b5) (neg2 b31) (neg2 b90) (neg2 b100) (neg2 b95) b191 (neg2 b86)
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b148 : v 148 := u6x1 (d3280 v h) b30 b113 (neg2 b86) (neg2 b90) b186
  have b74 : ¬ v 74 := u5x2 (d2324 v h) (neg2 b77) (neg2 b148) (neg2 b104) (neg2 b90)
  have b16 : v 16 := u3x2 h.g6.c930 (neg2 b148) (neg2 b77)
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b17 : ¬ v 17 := u4x3 h.g0.c28 (neg2 b2) (neg2 b5) (neg2 b16)
  exact u7x7 (d3105 v h) b191 b152 b154 (neg2 b77) b17 b119 b190

theorem d3573 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 140 ∨ v 228 ∨ v 226 ∨ v 142 ∨ ¬ v 60 ∨ ¬ v 32 ∨ ¬ v 100 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b227 : ¬ v 227 := u2x0 h.g11.c1570 (neg2 b74)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b81 : ¬ v 81 := u4x3 (d2473 v h) b227 b228 b226
  have b144 : ¬ v 144 := u5x0 (d3542 v h) (neg2 b43) (neg2 b32) (neg2 b100) (neg2 b86)
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  exact u4x4 (d2465 v h) (neg2 b140) b143 b144 b142

theorem d3574 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 6 ∨ v 40 ∨ ¬ v 38 ∨ ¬ v 80 ∨ v 19 ∨ ¬ v 17 ∨ v 5 ∨ ¬ v 2 ∨ v 226 ∨ v 222 ∨ v 198 ∨ v 186 ∨ v 176 ∨ v 147 ∨ v 142 ∨ ¬ v 60 ∨ ¬ v 32 ∨ ¬ v 100 ∨ ¬ v 77 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b188 : ¬ v 188 := u3x0 h.g8.c1176 (neg2 b115) b6
  have b178 : ¬ v 178 := u3x0 h.g8.c1131 (neg2 b115) b5
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b74 : ¬ v 74 := u9x0 (d3573 v h) (neg2 b140) b228 b226 b142 (neg2 b60) (neg2 b32) (neg2 b100) (neg2 b86)
  have b162 : ¬ v 162 := u2x0 h.g7.c1012 b74
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b30 : ¬ v 30 := u12x0 (d2230 v h) b128 (neg2 b179) (neg2 b2) b222 b198 b129 b40 (neg2 b86) (neg2 b80) b167 b162
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b16 : v 16 := u8x3 (d3286 v h) (neg2 b145) b201 (neg2 b100) b19 b147 (neg2 b77) (neg2 b51)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b37 : ¬ v 37 := u4x2 h.g2.c280 (neg2 b16) (neg2 b17) (neg2 b38)
  exact u3x3 h.g6.c933 (neg2 b148) (neg2 b80) b37

theorem d3575 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ v 228 ∨ v 200 ∨ ¬ v 24 ∨ v 152 ∨ v 154 ∨ v 31 ∨ v 226 ∨ v 198 ∨ ¬ v 26 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inl z))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b201 : ¬ v 201 := u3x0 h.g9.c1319 (neg2 b150) b31
  have b153 : v 153 := u4x3 (d2467 v h) b152 b154 (neg2 b150)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b81 : v 81 := u2x1 h.g6.c958 (neg2 b153)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b47 : ¬ v 47 := u4x3 h.g3.c370 (neg2 b24) (neg2 b26) (neg2 b45)
  exact u3x3 h.g11.c1575 (neg2 b227) (neg2 b56) b47

theorem d3576 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 24 ∨ v 5 ∨ v 31 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 226 ∨ v 222 ∨ v 198 ∨ v 190 ∨ v 186 ∨ v 176 ∨ v 147 ∨ v 142 ∨ ¬ v 60 ∨ ¬ v 100 ∨ ¬ v 95 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b17 : v 17 := u7x4 (d3105 v h) b191 b152 b154 (neg2 b77) b119 b190
  have b19 : ¬ v 19 := u4x1 h.g2.c244 (neg2 b17) (neg2 b24) (neg2 b26)
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b40 : ¬ v 40 := u4x3 h.g3.c349 (neg2 b24) (neg2 b26) (neg2 b38)
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b150 : ¬ v 150 := u11x0 (d3575 v h) b228 b200 (neg2 b24) b152 b154 b31 b226 b198 (neg2 b26) (neg2 b95)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b178 : ¬ v 178 := u3x0 h.g8.c1131 (neg2 b115) b5
  have b6 : v 6 := u21x1 (d3574 v h) (neg2 b115) b40 (neg2 b38) (neg2 b80) b19 (neg2 b17) b5 (neg2 b2) b226 b222 b198 b186 b176 b147 b142 (neg2 b60) (neg2 b32) (neg2 b100) (neg2 b77) (neg2 b86)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b15 : ¬ v 15 := u4x2 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b17)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b144 : ¬ v 144 := u3x0 h.g6.c907 (neg2 b85) b22
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  exact u4x4 (d2465 v h) (neg2 b140) b143 b144 b142

theorem d3577 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 5 ∨ v 31 ∨ ¬ v 90 ∨ ¬ v 100 ∨ ¬ v 95 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b17 : v 17 := u7x4 (d3105 v h) b191 b152 b154 (neg2 b77) b119 b190
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b226 : ¬ v 226 := u2x0 h.g11.c1557 (neg2 b69)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b80 : ¬ v 80 := u19x0 (d3576 v h) (neg2 b24) b5 b31 (neg2 b2) (neg2 b3) b226 b222 b198 b190 b186 b176 b147 b142 (neg2 b60) (neg2 b100) (neg2 b95) b191 (neg2 b86)
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b33 : v 33 := u6x1 (d3053 v h) (neg2 b150) b31 b80 (neg2 b86) (neg2 b51)
  have b25 : ¬ v 25 := u4x0 h.g3.c331 (neg2 b26) (neg2 b32) (neg2 b33)
  have b23 : v 23 := u7x0 (d3098 v h) b25 b196 b244 (neg2 b85) b113 (neg2 b51)
  have b30 : ¬ v 30 := u4x2 h.g2.c324 (neg2 b23) (neg2 b26) (neg2 b33)
  have b16 : ¬ v 16 := u4x0 h.g2.c238 (neg2 b17) (neg2 b23) (neg2 b24)
  have b148 : v 148 := u6x1 (d3280 v h) b30 b113 (neg2 b86) (neg2 b90) b186
  exact u3x3 h.g6.c930 (neg2 b148) (neg2 b77) b16

theorem d3578 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 140 ∨ ¬ v 115 ∨ ¬ v 17 ∨ v 226 ∨ v 142 ∨ ¬ v 60 ∨ ¬ v 32 ∨ ¬ v 100 ∨ ¬ v 77 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b228 : v 228 := u9x2 (d3573 v h) (neg2 b74) (neg2 b140) b226 b142 (neg2 b60) (neg2 b32) (neg2 b100) (neg2 b86)
  have b144 : ¬ v 144 := u5x0 (d3542 v h) (neg2 b43) (neg2 b32) (neg2 b100) (neg2 b86)
  have b45 : v 45 := u3x2 h.g11.c1580 (neg2 b228) (neg2 b115)
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b15 : ¬ v 15 := u4x0 h.g2.c296 (neg2 b17) (neg2 b43) (neg2 b45)
  exact u3x3 h.g6.c899 (neg2 b143) (neg2 b77) b15

theorem d3579 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 128 ∨ v 33 ∨ ¬ v 145 ∨ v 248 ∨ ¬ v 69 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b246 : ¬ v 246 := u2x0 h.g12.c1751 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b249 : ¬ v 249 := u3x0 h.g12.c1780 (neg2 b145) b30
  have b247 : ¬ v 247 := u6x4 (d3092 v h) b33 b128 b198 b201 (neg2 b86)
  exact u5x5 h.g12.c1748 (neg2 b86) b246 b247 b248 b249

theorem d3580 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 45 ∨ v 162 ∨ ¬ v 145 ∨ ¬ v 38 ∨ ¬ v 80 ∨ ¬ v 17 ∨ ¬ v 51 ∨ v 147 ∨ ¬ v 100 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b19 : ¬ v 19 := u4x1 h.g2.c286 (neg2 b17) (neg2 b38) (neg2 b40)
  have b47 : ¬ v 47 := u4x3 h.g3.c433 (neg2 b38) (neg2 b40) (neg2 b45)
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  have b88 : ¬ v 88 := u3x1 h.g4.c641 (neg2 b104) b47
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b16 : v 16 := u8x3 (d3286 v h) (neg2 b145) b201 (neg2 b100) b19 b147 (neg2 b77) (neg2 b51)
  have b37 : v 37 := u3x2 h.g6.c933 (neg2 b148) (neg2 b80)
  exact u4x4 h.g2.c280 (neg2 b16) (neg2 b17) (neg2 b37) (neg2 b38)

theorem d3581 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 128 ∨ v 40 ∨ v 167 ∨ v 162 ∨ ¬ v 179 ∨ v 248 ∨ ¬ v 80 ∨ ¬ v 90 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b30 : v 30 := u7x0 (d3579 v h) b128 b33 (neg2 b145) b248 (neg2 b69) (neg2 b86)
  exact u12x12 (d2230 v h) (neg2 b30) b128 (neg2 b179) (neg2 b2) b222 b198 b129 b40 (neg2 b86) (neg2 b80) b167 b162

theorem d3582 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 80 ∨ v 24 ∨ ¬ v 17 ∨ v 5 ∨ v 31 ∨ ¬ v 90 ∨ ¬ v 100 ∨ ¬ v 95 ∨ v 8 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b157 : ¬ v 157 := u3x0 h.g7.c984 (neg2 b69) b8
  have b246 : ¬ v 246 := u2x0 h.g12.c1751 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 h.g11.c1714 (neg2 b69)
  have b226 : ¬ v 226 := u2x0 h.g11.c1557 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b248 : ¬ v 248 := u3x0 h.g12.c1774 (neg2 b115) b31
  have b200 : ¬ v 200 := u3x0 h.g9.c1312 (neg2 b115) b31
  have b196 : ¬ v 196 := u3x0 h.g9.c1267 (neg2 b115) b24
  have b244 : ¬ v 244 := u3x0 h.g12.c1737 (neg2 b115) b24
  have b178 : ¬ v 178 := u3x0 h.g8.c1131 (neg2 b115) b5
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b155 : ¬ v 155 := u3x1 h.g8.c1184 (neg2 b189) b8
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b74 : ¬ v 74 := u11x0 (d3578 v h) (neg2 b140) (neg2 b115) (neg2 b17) b226 b142 (neg2 b60) (neg2 b32) (neg2 b100) (neg2 b77) (neg2 b86)
  have b162 : ¬ v 162 := u2x0 h.g7.c1012 b74
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b81 : v 81 := u17x0 (d3518 v h) b244 b200 b248 b196 b162 b172 b157 b246 b242 b198 b194 (neg2 b26) (neg2 b32) b164 (neg2 b85) (neg2 b86)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b40 : ¬ v 40 := u11x0 (d3580 v h) (neg2 b45) b162 (neg2 b145) (neg2 b38) (neg2 b80) (neg2 b17) (neg2 b51) b147 (neg2 b100) (neg2 b77)
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  have b163 : ¬ v 163 := u3x0 h.g7.c1026 (neg2 b80) b40
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b47 : v 47 := u3x2 h.g11.c1575 (neg2 b227) (neg2 b56)
  have b46 : v 46 := u3x2 h.g11.c1574 (neg2 b227) (neg2 b55)
  have b19 : ¬ v 19 := u4x1 h.g2.c307 (neg2 b17) (neg2 b45) (neg2 b47)
  have b33 : ¬ v 33 := u4x1 h.g3.c415 (neg2 b32) (neg2 b46) (neg2 b47)
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  exact u10x10 (d3581 v h) b33 b128 b40 b167 b162 (neg2 b179) b248 (neg2 b80) (neg2 b90) (neg2 b86)

theorem d3583 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 45 ∨ ¬ v 81 ∨ ¬ v 17 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u3x2 h.g6.c861 (neg2 b138) (neg2 b81)
  have b21 : v 21 := u3x2 h.g6.c858 (neg2 b138) (neg2 b77)
  exact u4x4 h.g2.c309 (neg2 b17) (neg2 b21) (neg2 b45) (neg2 b49)

theorem d3584 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 45 ∨ ¬ v 81 ∨ ¬ v 17 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b128 : v 128 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u3x2 h.g5.c795 (neg2 b128) (neg2 b77)
  have b47 : v 47 := u3x2 h.g6.c798 (neg2 b128) (neg2 b81)
  exact u4x4 h.g2.c307 (neg2 b17) (neg2 b19) (neg2 b45) (neg2 b47)

theorem d3585 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ v 24 ∨ ¬ v 17 ∨ v 5 ∨ v 31 ∨ ¬ v 51 ∨ v 246 ∨ v 242 ∨ v 198 ∨ v 194 ∨ v 176 ∨ ¬ v 100 ∨ ¬ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b201 : ¬ v 201 := u3x0 h.g9.c1319 (neg2 b150) b31
  have b249 : ¬ v 249 := u3x0 h.g12.c1781 (neg2 b150) b31
  have b245 : ¬ v 245 := u3x0 h.g12.c1744 (neg2 b150) b24
  have b179 : ¬ v 179 := u3x0 h.g8.c1138 (neg2 b150) b5
  have b153 : v 153 := u4x3 (d2467 v h) b152 b154 (neg2 b150)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b81 : v 81 := u2x1 h.g6.c958 (neg2 b153)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b138 : ¬ v 138 := u5x0 (d3583 v h) (neg2 b45) (neg2 b81) (neg2 b17) (neg2 b77)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b128 : ¬ v 128 := u5x0 (d3584 v h) (neg2 b45) (neg2 b81) (neg2 b17) (neg2 b77)
  have b33 : v 33 := u6x0 (d3092 v h) b128 b198 b201 (neg2 b247) (neg2 b86)
  have b25 : ¬ v 25 := u4x0 h.g3.c331 (neg2 b26) (neg2 b32) (neg2 b33)
  have b55 : ¬ v 55 := u3x1 h.g12.c1731 (neg2 b243) b25
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b196 : v 196 := u6x2 (d3425 v h) (neg2 b51) b201 b195 (neg2 b100) (neg2 b104)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b22 : v 22 := u3x2 h.g9.c1265 (neg2 b196) (neg2 b105)
  have b29 : v 29 := u3x2 h.g9.c1310 (neg2 b200) (neg2 b105)
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b26) (neg2 b29) (neg2 b33)

theorem d3586 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 100 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : ¬ v 31 := u5x0 (d3572 v h) (neg2 b100) b8 b191 (neg2 b86)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b91 : ¬ v 91 := u5x0 (d3559 v h) (neg2 b100) b8 b191 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b246 : ¬ v 246 := u2x0 h.g12.c1751 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 h.g11.c1714 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b17 : v 17 := u7x4 (d3105 v h) b191 b152 b154 (neg2 b77) b119 b190
  have b24 : ¬ v 24 := u8x0 (d3577 v h) b5 b31 (neg2 b90) (neg2 b100) (neg2 b95) b191 (neg2 b86)
  have b150 : ¬ v 150 := u14x0 (d3585 v h) b24 (neg2 b17) b5 b31 (neg2 b51) b246 b242 b198 b194 b176 (neg2 b100) (neg2 b95) (neg2 b86)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b118 : v 118 := u3x2 (d3072 v h) (neg2 b115) b119
  have b80 : ¬ v 80 := u11x1 (d3582 v h) (neg2 b115) b24 (neg2 b17) b5 b31 (neg2 b90) (neg2 b100) (neg2 b95) b8 (neg2 b86)
  exact u2x2 h.g5.c730 (neg2 b118) b80

theorem d3588 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 178 ∨ v 148 ∨ ¬ v 74 ∨ ¬ v 90 ∨ ¬ v 77 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b29 : v 29 := u3x2 h.g12.c1772 (neg2 b248) (neg2 b105)
  have b138 : v 138 := u2x1 (d3076 v h) (neg2 b135)
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b30 : ¬ v 30 := u5x2 (d3175 v h) (neg2 b74) (neg2 b29) (neg2 b90) (neg2 b60)
  have b21 : v 21 := u3x2 h.g6.c858 (neg2 b138) (neg2 b77)
  have b113 : v 113 := u6x2 (d3280 v h) b30 b148 (neg2 b86) (neg2 b90) b186
  have b16 : ¬ v 16 := u4x2 h.g0.c32 (neg2 b2) (neg2 b13) (neg2 b21)
  exact u3x3 h.g5.c702 (neg2 b113) (neg2 b77) b16

theorem d3589 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 178 ∨ v 148 ∨ v 17 ∨ v 31 ∨ ¬ v 90 ∨ ¬ v 77 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b152 : v 152 := u7x1 (d3105 v h) b191 b154 (neg2 b77) b17 b119 b190
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b248 : ¬ v 248 := u7x0 (d3588 v h) (neg2 b178) b148 (neg2 b74) (neg2 b90) (neg2 b77) (neg2 b86)
  have b247 : v 247 := u8x2 (d3426 v h) b191 b248 b17 b31 b190 (neg2 b77) (neg2 b86)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b201 : ¬ v 201 := u3x0 h.g9.c1319 (neg2 b150) b31
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b128 : v 128 := u10x4 (d3556 v h) b190 b33 b192 b31 b248 b17 (neg2 b77) b191 (neg2 b86)
  have b56 : ¬ v 56 := u3x1 h.g12.c1769 (neg2 b247) b33
  have b19 : v 19 := u3x2 h.g5.c795 (neg2 b128) (neg2 b77)
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b29 : v 29 := u3x2 h.g9.c1310 (neg2 b200) (neg2 b105)
  have b9 : v 9 := u3x2 h.g8.c1133 (neg2 b178) (neg2 b125)
  have b30 : ¬ v 30 := u5x2 (d3175 v h) (neg2 b74) (neg2 b29) (neg2 b90) (neg2 b60)
  have b16 : ¬ v 16 := u4x2 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b19)
  have b113 : v 113 := u6x2 (d3280 v h) b30 b148 (neg2 b86) (neg2 b90) b186
  exact u3x3 h.g5.c702 (neg2 b113) (neg2 b77) b16

theorem d3590 (v : Nat → Prop) (h : Inputs v) : v 108 ∨ ¬ v 33 ∨ ¬ v 105 ∨ v 143 ∨ ¬ v 90 ∨ ¬ v 26 ∨ ¬ v 85 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b108 : ¬ v 108 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b26) (neg2 b29) (neg2 b33)

theorem d3591 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 31 ∨ ¬ v 90 ∨ ¬ v 100 ∨ ¬ v 95 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b152 : v 152 := u7x1 (d3105 v h) b191 b154 (neg2 b77) b17 b119 b190
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b6 : v 6 := u3x2 h.g6.c953 (neg2 b152) (neg2 b69)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b44 : v 44 := u3x2 h.g4.c507 (neg2 b90) (neg2 b74)
  have b148 : ¬ v 148 := u5x1 (d2324 v h) (neg2 b77) (neg2 b74) (neg2 b104) (neg2 b90)
  have b45 : ¬ v 45 := u4x3 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b43)
  have b144 : ¬ v 144 := u5x0 (d3542 v h) (neg2 b43) (neg2 b32) (neg2 b100) (neg2 b86)
  have b81 : ¬ v 81 := u3x1 h.g4.c554 (neg2 b95) b45
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b33 : v 33 := u9x0 (d3589 v h) (neg2 b178) b148 b17 b31 (neg2 b90) (neg2 b77) b191 (neg2 b86)
  have b108 : v 108 := u8x0 (d3590 v h) (neg2 b33) (neg2 b105) b143 (neg2 b90) (neg2 b26) (neg2 b85) (neg2 b86)
  have b15 : v 15 := u3x2 h.g5.c671 (neg2 b108) (neg2 b77)
  have b16 : ¬ v 16 := u4x1 h.g2.c295 (neg2 b15) (neg2 b43) (neg2 b44)
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b30 : v 30 := u6x0 (d3280 v h) b148 b113 (neg2 b86) (neg2 b90) b186
  have b23 : v 23 := u7x0 (d3362 v h) b187 (neg2 b85) b113 b148 b147 b186
  exact u4x4 h.g2.c324 (neg2 b23) (neg2 b26) (neg2 b30) (neg2 b33)

theorem d3592 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 16 ∨ ¬ v 17 ∨ ¬ v 90 ∨ ¬ v 100 ∨ ¬ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b23 : v 23 := u7x0 (d3362 v h) b187 (neg2 b85) b113 b148 b147 b186
  have b9 : ¬ v 9 := u4x1 h.g0.c51 (neg2 b2) (neg2 b23) (neg2 b26)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b160 : ¬ v 160 := u3x1 h.g8.c1140 (neg2 b179) b9
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b19 : v 19 := u8x4 (d3286 v h) (neg2 b145) b201 (neg2 b100) b16 b147 (neg2 b77) (neg2 b51)
  have b88 : v 88 := u2x1 h.g6.c934 (neg2 b149)
  have b144 : ¬ v 144 := u4x3 (d3018 v h) (neg2 b85) (neg2 b86) (neg2 b149)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b45 : ¬ v 45 := u4x2 h.g2.c307 (neg2 b17) (neg2 b19) (neg2 b47)
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  exact u3x3 h.g4.c554 (neg2 b95) (neg2 b81) b45

theorem d3593 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 196 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 51 ∨ v 222 ∨ v 194 ∨ v 186 ∨ v 147 ∨ ¬ v 85 ∨ ¬ v 95 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : ¬ v 16 := u4x2 h.g0.c28 (neg2 b2) (neg2 b5) (neg2 b17)
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b23 : v 23 := u7x0 (d3362 v h) b187 (neg2 b85) b113 b148 b147 b186
  have b24 : ¬ v 24 := u4x3 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b23)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b110 : ¬ v 110 := u3x1 h.g8.c1221 (neg2 b192) b16
  have b244 : ¬ v 244 := u3x0 h.g12.c1737 (neg2 b115) b24
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b80 : v 80 := u8x4 (d3099 v h) (neg2 b85) (neg2 b5) b196 b244 (neg2 b2) (neg2 b51) b25
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b155 : ¬ v 155 := u3x1 h.g8.c1184 (neg2 b189) b8
  have b37 : ¬ v 37 := u4x2 h.g0.c91 (neg2 b2) (neg2 b5) (neg2 b38)
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b225 : ¬ v 225 := u3x0 h.g11.c1549 (neg2 b145) b37
  have b87 : ¬ v 87 := u3x1 h.g6.c940 (neg2 b149) b37
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b223 : v 223 := u4x0 (d2472 v h) b225 (neg2 b80) b222
  have b211 : v 211 := u5x1 (d3213 v h) b87 (neg2 b77) (neg2 b51) b16
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b39 : v 39 := u3x2 h.g11.c1536 (neg2 b223) (neg2 b55)
  have b18 : v 18 := u3x2 h.g10.c1425 (neg2 b211) (neg2 b55)
  exact u4x4 h.g2.c285 (neg2 b17) (neg2 b18) (neg2 b38) (neg2 b39)

theorem d3594 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b91 : ¬ v 91 := u5x0 (d3559 v h) (neg2 b100) b8 b191 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 h.g11.c1714 (neg2 b69)
  have b246 : ¬ v 246 := u2x0 h.g12.c1751 (neg2 b69)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b31 : ¬ v 31 := u5x0 (d3572 v h) (neg2 b100) b8 b191 (neg2 b86)
  have b5 : v 5 := u5x0 (d3586 v h) (neg2 b100) b8 b191 (neg2 b86)
  have b17 : v 17 := u7x0 (d3591 v h) b31 (neg2 b90) (neg2 b100) (neg2 b95) b191 (neg2 b86)
  have b16 : ¬ v 16 := u4x2 h.g0.c28 (neg2 b2) (neg2 b5) (neg2 b17)
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b30 : v 30 := u6x0 (d3280 v h) b148 b113 (neg2 b86) (neg2 b90) b186
  have b23 : v 23 := u7x0 (d3362 v h) b187 (neg2 b85) b113 b148 b147 b186
  have b7 : ¬ v 7 := u4x1 h.g0.c71 (neg2 b2) (neg2 b30) (neg2 b32)
  have b24 : ¬ v 24 := u4x3 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b23)
  have b9 : ¬ v 9 := u4x1 h.g0.c51 (neg2 b2) (neg2 b23) (neg2 b26)
  have b33 : ¬ v 33 := u4x3 h.g2.c324 (neg2 b23) (neg2 b26) (neg2 b30)
  have b25 : ¬ v 25 := u4x1 h.g2.c323 (neg2 b23) (neg2 b30) (neg2 b32)
  have b179 : ¬ v 179 := u7x0 (d3592 v h) b16 (neg2 b17) (neg2 b90) (neg2 b100) (neg2 b95) (neg2 b86)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b120 : ¬ v 120 := u3x1 h.g8.c1132 (neg2 b178) b7
  have b125 : ¬ v 125 := u3x1 h.g8.c1133 (neg2 b178) b9
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b192 : ¬ v 192 := u14x0 (d3593 v h) b196 b25 (neg2 b17) (neg2 b5) (neg2 b2) (neg2 b51) b222 b194 b186 b147 (neg2 b85) (neg2 b95) b8
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b201 : ¬ v 201 := u3x0 h.g9.c1319 (neg2 b150) b31
  have b249 : ¬ v 249 := u3x0 h.g12.c1781 (neg2 b150) b31
  have b245 : ¬ v 245 := u3x0 h.g12.c1744 (neg2 b150) b24
  have b195 : v 195 := u6x3 (d3425 v h) (neg2 b51) b201 b196 (neg2 b100) (neg2 b104)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b247 : ¬ v 247 := u3x0 h.g12.c1769 (neg2 b56) b33
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b22 : v 22 := u3x2 h.g12.c1735 (neg2 b244) (neg2 b105)
  have b29 : v 29 := u3x2 h.g12.c1772 (neg2 b248) (neg2 b105)
  exact u4x4 h.g2.c316 (neg2 b22) (neg2 b23) (neg2 b29) (neg2 b30)

theorem d3597 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 120 ∨ ¬ v 119 ∨ ¬ v 145 ∨ ¬ v 31 ∨ ¬ v 90 ∨ v 186 ∨ ¬ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b119 : v 119 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b87 : v 87 := u2x1 h.g5.c737 (neg2 b119)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b30 : v 30 := u6x0 (d3280 v h) b148 b113 (neg2 b86) (neg2 b90) b186
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b88 : v 88 := u2x1 h.g6.c934 (neg2 b149)
  have b37 : v 37 := u3x2 h.g6.c940 (neg2 b149) (neg2 b87)
  have b45 : v 45 := u3x2 h.g5.c743 (neg2 b119) (neg2 b88)
  have b38 : ¬ v 38 := u4x3 h.g3.c385 (neg2 b30) (neg2 b31) (neg2 b37)
  have b80 : ¬ v 80 := u3x1 h.g4.c553 (neg2 b95) b38
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b124 : v 124 := u3x1 (d3073 v h) (neg2 b120) b123
  have b32 : v 32 := u3x2 h.g5.c773 (neg2 b124) (neg2 b86)
  have b46 : v 46 := u3x2 h.g5.c774 (neg2 b124) (neg2 b88)
  exact u4x4 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b45) (neg2 b46)

theorem d3598 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 16 ∨ ¬ v 145 ∨ ¬ v 31 ∨ v 147 ∨ ¬ v 99 ∨ ¬ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  exact u4x4 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b45) (neg2 b46)

theorem d3599 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 99 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b123 : v 123 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b80 : v 80 := u2x1 h.g5.c761 (neg2 b123)
  have b25 : v 25 := u3x2 h.g5.c765 (neg2 b123) (neg2 b78)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  exact u4x4 h.g3.c348 (neg2 b24) (neg2 b25) (neg2 b38) (neg2 b39)

theorem d3600 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 6 ∨ v 7 ∨ v 16 ∨ v 118 ∨ v 5 ∨ ¬ v 31 ∨ ¬ v 90 ∨ v 194 ∨ v 186 ∨ v 177 ∨ v 176 ∨ ¬ v 99 ∨ ¬ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b195 : ¬ v 195 := u4x3 h.g13.c2089 (neg2 b95) (neg2 b99) (neg2 b192)
  have b178 : ¬ v 178 := u3x0 h.g8.c1131 (neg2 b115) b5
  have b119 : v 119 := u3x1 (d3072 v h) (neg2 b115) b118
  have b188 : ¬ v 188 := u3x0 h.g8.c1176 (neg2 b115) b6
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b155 : ¬ v 155 := u3x1 h.g8.c1139 (neg2 b179) b7
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b120 : ¬ v 120 := u9x1 (d3597 v h) b16 (neg2 b119) (neg2 b145) (neg2 b31) (neg2 b90) b186 (neg2 b95) (neg2 b86)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  exact u2x2 h.g9.c1264 (neg2 b196) b120

theorem d3601 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 16 ∨ ¬ v 32 ∨ v 17 ∨ v 5 ∨ ¬ v 31 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b100 : ¬ v 100 := u4x0 (d3594 v h) b8 b191 (neg2 b86)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b76 : ¬ v 76 := u3x1 h.g4.c590 (neg2 b99) b8
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b30 : v 30 := u6x0 (d3280 v h) b148 b113 (neg2 b86) (neg2 b90) b186
  have b7 : ¬ v 7 := u4x1 h.g0.c71 (neg2 b2) (neg2 b30) (neg2 b32)
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b153 : ¬ v 153 := u3x0 h.g6.c961 (neg2 b77) b17
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b157 : ¬ v 157 := u3x0 h.g7.c984 (neg2 b69) b8
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b192 : ¬ v 192 := u15x0 (d3600 v h) b6 b7 b16 b118 b5 (neg2 b31) (neg2 b90) b194 b186 b177 b176 (neg2 b99) (neg2 b95) (neg2 b86)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b195 : ¬ v 195 := u4x3 h.g13.c2090 (neg2 b95) (neg2 b99) (neg2 b193)
  have b196 : ¬ v 196 := u4x3 h.g13.c2091 (neg2 b95) (neg2 b99) (neg2 b193)
  have b154 : v 154 := u4x1 (d2467 v h) b152 (neg2 b150) b153
  have b189 : ¬ v 189 := u3x0 h.g8.c1183 (neg2 b150) b6
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b159 : v 159 := u4x2 (d2468 v h) b158 (neg2 b155) b157
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  have b87 : v 87 := u2x1 h.g5.c706 (neg2 b114)
  have b38 : v 38 := u3x2 h.g7.c971 (neg2 b154) (neg2 b87)
  have b39 : v 39 := u3x2 h.g7.c1002 (neg2 b159) (neg2 b87)
  exact u4x4 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b38) (neg2 b39)

theorem d3602 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 31 ∨ ¬ v 3 ∨ ¬ v 90 ∨ ¬ v 24 ∨ ¬ v 78 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  exact u5x5 (d2651 v h) b22 b29 (neg2 b90) (neg2 b86) (neg2 b78)

theorem d3603 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 17 ∨ v 5 ∨ ¬ v 31 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b100 : ¬ v 100 := u4x0 (d3594 v h) b8 b191 (neg2 b86)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b76 : ¬ v 76 := u3x1 h.g4.c590 (neg2 b99) b8
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b6 : ¬ v 6 := u7x0 (d3602 v h) (neg2 b31) (neg2 b3) (neg2 b90) (neg2 b24) (neg2 b78) (neg2 b86)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b16 : v 16 := u9x1 (d3601 v h) b6 (neg2 b32) b17 b5 (neg2 b31) b8 b191 (neg2 b86)
  have b145 : ¬ v 145 := u8x2 (d3598 v h) (neg2 b32) (neg2 b16) (neg2 b31) b147 (neg2 b99) (neg2 b95) (neg2 b86)
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b113 : v 113 := u3x2 (d3071 v h) (neg2 b110) b114
  have b80 : v 80 := u2x1 h.g5.c699 (neg2 b113)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  exact u4x4 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b38) (neg2 b39)

theorem d3604 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 190 ∨ ¬ v 99 ∨ ¬ v 95 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inl z))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b192 : ¬ v 192 := u4x2 h.g13.c2089 (neg2 b95) (neg2 b99) (neg2 b195)
  have b193 : ¬ v 193 := u4x2 h.g13.c2090 (neg2 b95) (neg2 b99) (neg2 b195)
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d3605 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 195 ∨ v 123 ∨ v 157 ∨ v 194 ∨ v 158 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b159 : ¬ v 159 := u3x0 h.g7.c1001 (neg2 b86) b32
  have b124 : ¬ v 124 := u3x0 h.g5.c773 (neg2 b86) b32
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d3606 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b100 : ¬ v 100 := u4x0 (d3594 v h) b8 b191 (neg2 b86)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b76 : ¬ v 76 := u3x1 h.g4.c590 (neg2 b99) b8
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b157 : ¬ v 157 := u3x0 h.g7.c984 (neg2 b69) b8
  have b123 : ¬ v 123 := u3x0 (d3599 v h) (neg2 b99) (neg2 b95)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b195 : ¬ v 195 := u5x0 (d3604 v h) b190 (neg2 b99) (neg2 b95) b191
  have b32 : v 32 := u7x0 (d3605 v h) b195 b123 b157 b194 b158 (neg2 b86)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b5 : v 5 := u7x2 (d3603 v h) (neg2 b32) b17 (neg2 b31) b8 b191 (neg2 b86)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b113 : ¬ v 113 := u3x0 h.g5.c703 (neg2 b78) b23
  have b148 : ¬ v 148 := u3x0 h.g6.c931 (neg2 b78) b23
  exact u6x6 (d3280 v h) b30 b148 b113 (neg2 b86) (neg2 b90) b186

theorem d3607 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 17 ∨ ¬ v 99 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  exact u4x4 h.g2.c285 (neg2 b17) (neg2 b18) (neg2 b38) (neg2 b39)

theorem d3608 (v : Nat → Prop) (h : Inputs v) : v 152 ∨ v 119 ∨ v 154 ∨ v 190 ∨ ¬ v 99 ∨ ¬ v 95 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b152 : ¬ v 152 := fun z => rejected (Or.inl z)
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b17 : v 17 := u7x4 (d3105 v h) b191 b152 b154 (neg2 b77) b119 b190
  have b80 : ¬ v 80 := u4x0 (d3607 v h) (neg2 b17) (neg2 b99) (neg2 b95)
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b153 : v 153 := u4x3 (d2467 v h) b152 b154 (neg2 b150)
  have b81 : v 81 := u2x1 h.g6.c958 (neg2 b153)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  exact u4x4 h.g2.c306 (neg2 b17) (neg2 b18) (neg2 b45) (neg2 b46)

theorem d3609 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b95 : v 95 := u4x0 (d3530 v h) b8 b191 (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b100 : ¬ v 100 := u4x0 (d3594 v h) b8 b191 (neg2 b86)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b76 : ¬ v 76 := u3x1 h.g4.c590 (neg2 b99) b8
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b31 : ¬ v 31 := u4x0 (d3606 v h) b8 b191 (neg2 b86)
  have b79 : ¬ v 79 := u3x1 h.g4.c552 (neg2 b95) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b152 : v 152 := u7x0 (d3608 v h) b119 b154 b190 (neg2 b99) (neg2 b95) b191
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b6 : v 6 := u3x2 h.g6.c953 (neg2 b152) (neg2 b69)
  have b5 : v 5 := u3x2 h.g6.c952 (neg2 b152) (neg2 b51)
  have b148 : ¬ v 148 := u5x1 (d2324 v h) (neg2 b77) (neg2 b74) (neg2 b104) (neg2 b90)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b29 : v 29 := u5x1 (d2651 v h) b22 (neg2 b90) (neg2 b86) (neg2 b78)
  have b113 : ¬ v 113 := u3x0 h.g5.c703 (neg2 b78) b23
  have b30 : ¬ v 30 := u5x2 (d3175 v h) (neg2 b74) (neg2 b29) (neg2 b90) (neg2 b60)
  exact u6x6 (d3280 v h) b30 b148 b113 (neg2 b86) (neg2 b90) b186

theorem d3610 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 5 ∨ v 192 ∨ v 153 ∨ v 154 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  exact u2x2 h.g8.c1226 (neg2 b193) b150

theorem d3611 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 192 ∨ v 153 ∨ v 204 ∨ v 15 ∨ v 169 ∨ v 154 ∨ v 109 ∨ v 62 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b51 : ¬ v 51 := u6x0 (d3610 v h) b5 b192 b153 b154 b191
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b74 : ¬ v 74 := u7x0 (d3491 v h) b192 b5 b178 (neg2 b75) b204 b191
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  have b190 : v 190 := u4x0 h.g8.c1196 b191 b192 b193
  have b181 : v 181 := u2x1 h.g8.c1197 (neg2 b190)
  have b175 : ¬ v 175 := u3x1 h.g8.c1205 (neg2 b190) b15
  have b202 : ¬ v 202 := u3x0 h.g9.c1342 (neg2 b181) b5
  have b52 : v 52 := u2x1 h.g7.c1098 b175
  have b203 : v 203 := u5x2 h.g9.c1331 (neg2 b75) b202 b204 b205
  exact u3x3 h.g9.c1348 (neg2 b203) (neg2 b52) b1

theorem d3612 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 9 ∨ v 192 ∨ v 163 ∨ ¬ v 96 ∨ ¬ v 104 ∨ ¬ v 85 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b162 : ¬ v 162 := u3x0 h.g7.c1014 (neg2 b51) b9
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  exact u8x8 (d2379 v h) (neg2 b96) (neg2 b85) b163 b162 (neg2 b26) (neg2 b193) b198 (neg2 b104)

theorem d3613 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 15 ∨ v 10 ∨ ¬ v 96 ∨ v 109 ∨ v 144 ∨ v 62 ∨ v 6 ∨ ¬ v 104 ∨ ¬ v 85 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b204 : ¬ v 204 := u2x0 h.g10.c1354 b130
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b154 : ¬ v 154 := u2x1 (d2871 v h) (neg2 b96)
  have b163 : ¬ v 163 := u3x0 h.g7.c1022 (neg2 b76) b10
  have b153 : ¬ v 153 := u3x0 h.g6.c960 (neg2 b76) b6
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b5 : v 5 := u10x0 (d3611 v h) b192 b153 b204 b15 b169 b154 b109 b62 b191
  have b9 : ¬ v 9 := u4x1 h.g0.c55 (neg2 b5) (neg2 b24) (neg2 b26)
  have b51 : ¬ v 51 := u8x0 (d3612 v h) b9 b192 b163 (neg2 b96) (neg2 b104) (neg2 b85) b191
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b140 : ¬ v 140 := u6x0 (d3404 v h) b143 b192 b191 b15 b144
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b74 : ¬ v 74 := u10x0 (d3484 v h) b179 b192 b6 b178 (neg2 b75) b134 b169 (neg2 b76) b191
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b190 : v 190 := u4x0 h.g8.c1196 b191 b192 b193
  have b181 : v 181 := u2x1 h.g8.c1197 (neg2 b190)
  have b175 : ¬ v 175 := u3x1 h.g8.c1205 (neg2 b190) b15
  have b206 : ¬ v 206 := u3x0 h.g10.c1379 (neg2 b181) b6
  have b52 : v 52 := u2x1 h.g7.c1098 b175
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b56 : ¬ v 56 := u3x1 h.g10.c1389 (neg2 b207) b10
  have b202 : v 202 := u5x1 h.g9.c1331 (neg2 b75) b203 b204 b205
  have b183 : v 183 := u2x0 h.g9.c1278 b56
  exact u3x3 h.g9.c1344 (neg2 b202) (neg2 b183) b9

theorem d3614 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 5 ∨ ¬ v 51 ∨ v 176 ∨ v 142 ∨ ¬ v 96 ∨ v 144 ∨ v 29 ∨ ¬ v 100 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b195 : ¬ v 195 := u4x3 h.g13.c2098 (neg2 b96) (neg2 b100) (neg2 b192)
  have b178 : ¬ v 178 := u3x0 h.g8.c1131 (neg2 b115) b5
  have b118 : v 118 := u3x2 (d3072 v h) (neg2 b115) b119
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b196 : v 196 := u6x2 (d3425 v h) (neg2 b51) b201 b195 (neg2 b100) (neg2 b104)
  have b45 : v 45 := u3x2 h.g5.c736 (neg2 b118) (neg2 b81)
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b46 : ¬ v 46 := u4x3 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b45)
  have b123 : v 123 := u3x2 (d3073 v h) (neg2 b120) b124
  exact u3x3 h.g5.c767 (neg2 b123) (neg2 b81) b46

theorem d3615 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 15 ∨ ¬ v 96 ∨ v 29 ∨ ¬ v 100 ∨ ¬ v 31 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b8 : v 8 := u3x0 (d3609 v h) b191 (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b6 : ¬ v 6 := u4x0 h.g1.c180 (neg2 b8) (neg2 b31) (neg2 b32)
  have b62 : ¬ v 62 := u3x0 h.g4.c479 (neg2 b86) b29
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b10 : ¬ v 10 := u4x1 h.g1.c142 (neg2 b8) (neg2 b18) (neg2 b19)
  have b76 : ¬ v 76 := u11x0 (d3613 v h) b15 b10 (neg2 b96) b109 b144 b62 b6 (neg2 b104) (neg2 b85) b191
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b238 : ¬ v 238 := u2x0 h.g11.c1677 (neg2 b69)
  have b226 : ¬ v 226 := u2x0 h.g11.c1557 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b204 : ¬ v 204 := u2x0 h.g10.c1354 b130
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b154 : ¬ v 154 := u2x1 (d2871 v h) (neg2 b96)
  have b192 : ¬ v 192 := u10x0 (d3614 v h) b5 (neg2 b51) b176 b142 (neg2 b96) b144 b29 (neg2 b100) (neg2 b31)
  have b153 : v 153 := u10x2 (d3611 v h) b5 b192 b204 b15 b169 b154 b109 b62 b191
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b81 : v 81 := u2x1 h.g6.c958 (neg2 b153)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b201 : v 201 := u5x1 (d3319 v h) (neg2 b193) (neg2 b104) (neg2 b96) b198
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b179 : ¬ v 179 := u3x0 h.g8.c1138 (neg2 b150) b5
  have b241 : ¬ v 241 := u3x0 h.g11.c1707 (neg2 b150) b17
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b57 : v 57 := u2x1 h.g11.c1569 (neg2 b227)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b34 : v 34 := u7x0 (d2344 v h) (neg2 b57) b29 b249 b33 (neg2 b86) (neg2 b90)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b20 : ¬ v 20 := u4x1 h.g2.c269 (neg2 b18) (neg2 b32) (neg2 b34)
  have b240 : ¬ v 240 := u3x0 h.g11.c1698 (neg2 b105) b15
  have b239 : ¬ v 239 := u3x0 h.g11.c1696 (neg2 b57) b20
  exact u5x5 h.g11.c1674 (neg2 b84) b238 b239 b240 b241

theorem d3616 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 30 ∨ ¬ v 51 ∨ v 186 ∨ v 147 ∨ ¬ v 96 ∨ v 6 ∨ ¬ v 100 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b195 : ¬ v 195 := u4x3 h.g13.c2098 (neg2 b96) (neg2 b100) (neg2 b192)
  have b118 : v 118 := u3x2 (d3072 v h) (neg2 b115) b119
  have b188 : ¬ v 188 := u3x0 h.g8.c1176 (neg2 b115) b6
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b196 : v 196 := u6x2 (d3425 v h) (neg2 b51) b201 b195 (neg2 b100) (neg2 b104)
  have b45 : v 45 := u3x2 h.g5.c736 (neg2 b118) (neg2 b81)
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b46 : ¬ v 46 := u4x3 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b45)
  have b123 : v 123 := u3x2 (d3073 v h) (neg2 b120) b124
  exact u3x3 h.g5.c767 (neg2 b123) (neg2 b81) b46

theorem d3617 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 31 ∨ v 95 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u2x0 (d3473 v h) b95
  have b8 : v 8 := u3x0 (d3609 v h) b191 (neg2 b86)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b6 : ¬ v 6 := u4x0 h.g1.c180 (neg2 b8) (neg2 b31) (neg2 b32)
  have b62 : ¬ v 62 := u3x0 h.g4.c479 (neg2 b86) b29
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b94 : ¬ v 94 := u2x0 (d3313 v h) b6
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b154 : ¬ v 154 := u2x1 (d2871 v h) (neg2 b96)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b10 : ¬ v 10 := u4x1 h.g1.c142 (neg2 b8) (neg2 b18) (neg2 b19)
  have b15 : ¬ v 15 := u4x2 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b18)
  have b76 : ¬ v 76 := u11x0 (d3613 v h) b15 b10 (neg2 b96) b109 b144 b62 b6 (neg2 b104) (neg2 b85) b191
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b5 : v 5 := u8x0 (d3615 v h) b15 (neg2 b96) b29 (neg2 b100) (neg2 b31) b191 (neg2 b86)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b192 : ¬ v 192 := u9x0 (d3616 v h) b30 (neg2 b51) b186 b147 (neg2 b96) b6 (neg2 b100) (neg2 b31)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b196 : ¬ v 196 := u4x3 h.g13.c2100 (neg2 b96) (neg2 b100) (neg2 b193)
  have b195 : ¬ v 195 := u4x3 h.g13.c2099 (neg2 b96) (neg2 b100) (neg2 b193)
  have b201 : v 201 := u5x1 (d3319 v h) (neg2 b193) (neg2 b104) (neg2 b96) b198
  have b153 : v 153 := u4x3 (d2467 v h) b152 b154 (neg2 b150)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b113 : v 113 := u7x1 (d3140 v h) (neg2 b201) b30 b29 b33 (neg2 b86) (neg2 b51)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b80 : v 80 := u2x1 h.g5.c699 (neg2 b113)
  have b38 : ¬ v 38 := u12x0 (d2341 v h) (neg2 b155) (neg2 b26) (neg2 b160) (neg2 b18) (neg2 b80) (neg2 b24) (neg2 b19) (neg2 b31) (neg2 b32) b88 (neg2 b51)
  exact u3x3 h.g7.c964 (neg2 b153) (neg2 b80) b38

theorem d3618 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 95 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u2x0 (d3473 v h) b95
  have b100 : ¬ v 100 := u5x0 (d3617 v h) (neg2 b31) b95 b191 (neg2 b86)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b91 : ¬ v 91 := u2x0 h.g13.c1995 (neg2 b94)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  exact u11x11 (d3526 v h) (neg2 b31) (neg2 b2) (neg2 b15) (neg2 b16) (neg2 b90) (neg2 b5) (neg2 b6) (neg2 b78) b186 (neg2 b3) (neg2 b86)

theorem d3619 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 100 ∨ v 18 ∨ ¬ v 94 ∨ v 31 ∨ ¬ v 3 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b157 : ¬ v 157 := u3x0 h.g7.c985 (neg2 b70) b18
  have b91 : ¬ v 91 := u2x0 h.g13.c1995 (neg2 b94)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b196 : v 196 := u9x1 (d3519 v h) (neg2 b192) b31 (neg2 b94) b157 (neg2 b90) (neg2 b100) (neg2 b3) (neg2 b86)
  have b120 : ¬ v 120 := u3x1 h.g8.c1222 (neg2 b192) b18
  exact u2x2 h.g9.c1264 (neg2 b196) b120

theorem d3620 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 249 ∨ v 201 ∨ ¬ v 100 ∨ v 246 ∨ v 198 ∨ v 194 ∨ v 31 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b248 : ¬ v 248 := u3x0 h.g12.c1774 (neg2 b115) b31
  have b200 : ¬ v 200 := u3x0 h.g9.c1312 (neg2 b115) b31
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b195 : v 195 := u5x3 (d2436 v h) (neg2 b100) (neg2 b199) (neg2 b104) b194
  have b35 : v 35 := u3x2 h.g9.c1308 (neg2 b199) (neg2 b58)
  have b28 : v 28 := u3x2 h.g9.c1263 (neg2 b195) (neg2 b58)
  have b33 : v 33 := u3x2 h.g12.c1769 (neg2 b247) (neg2 b56)
  exact u4x4 h.g3.c335 (neg2 b26) (neg2 b28) (neg2 b33) (neg2 b35)

theorem d3621 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 153 ∨ v 144 ∨ v 124 ∨ v 7 ∨ v 177 ∨ v 142 ∨ v 176 ∨ ¬ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b178 : ¬ v 178 := u3x0 h.g8.c1132 (neg2 b120) b7
  have b123 : v 123 := u3x2 (d3073 v h) (neg2 b120) b124
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b80 : v 80 := u2x1 h.g5.c761 (neg2 b123)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b143 : ¬ v 143 := u5x1 (d3508 v h) (neg2 b80) (neg2 b153) (neg2 b6) (neg2 b3)
  exact u4x4 (d2465 v h) (neg2 b140) b143 b144 b142

theorem d3622 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 95 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b31 : ¬ v 31 := u4x0 (d3618 v h) b95 b191 (neg2 b86)
  have b96 : ¬ v 96 := u3x0 h.g4.c559 (neg2 b86) b31
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b3 : v 3 := u2x0 (d3473 v h) b95
  have b62 : ¬ v 62 := u2x0 h.g13.c1913 (neg2 b94)
  have b61 : ¬ v 61 := u2x0 h.g13.c1905 (neg2 b94)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b152 : ¬ v 152 := u3x0 h.g6.c954 (neg2 b70) b17
  have b8 : v 8 := u3x0 (d3609 v h) b191 (neg2 b86)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b7 : ¬ v 7 := u4x1 h.g0.c12 (neg2 b5) (neg2 b6) (neg2 b8)
  have b18 : ¬ v 18 := u4x3 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b15)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b91 : ¬ v 91 := u2x0 h.g13.c1995 (neg2 b94)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b72 : ¬ v 72 := u3x1 h.g4.c545 (neg2 b94) b31
  have b102 : ¬ v 102 := u2x0 h.g4.c620 b72
  have b246 : ¬ v 246 := u2x0 h.g12.c1752 (neg2 b70)
  have b198 : ¬ v 198 := u2x0 h.g9.c1290 (neg2 b70)
  have b190 : ¬ v 190 := u2x0 h.g8.c1200 (neg2 b70)
  have b176 : ¬ v 176 := u2x0 h.g7.c1110 (neg2 b70)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b192 : ¬ v 192 := u7x0 (d3619 v h) (neg2 b100) b18 (neg2 b94) b31 (neg2 b3) (neg2 b86)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b201 : ¬ v 201 := u3x0 h.g9.c1319 (neg2 b150) b31
  have b249 : ¬ v 249 := u3x0 h.g12.c1781 (neg2 b150) b31
  have b153 : v 153 := u4x3 (d2467 v h) b152 b154 (neg2 b150)
  have b120 : ¬ v 120 := u10x0 (d3621 v h) (neg2 b153) b144 b124 b7 b177 b142 b176 (neg2 b6) (neg2 b3)
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b195 : v 195 := u6x3 (d3425 v h) (neg2 b51) b201 b196 (neg2 b100) (neg2 b104)
  have b179 : ¬ v 179 := u16x0 (d3522 v h) (neg2 b153) (neg2 b150) b196 b31 (neg2 b15) (neg2 b16) (neg2 b5) (neg2 b6) (neg2 b90) (neg2 b26) (neg2 b32) (neg2 b85) (neg2 b3) b191 (neg2 b86)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b35 : v 35 := u3x2 h.g9.c1308 (neg2 b199) (neg2 b58)
  have b28 : v 28 := u3x2 h.g9.c1263 (neg2 b195) (neg2 b58)
  have b33 : v 33 := u3x2 h.g12.c1769 (neg2 b247) (neg2 b56)
  exact u4x4 h.g3.c335 (neg2 b26) (neg2 b28) (neg2 b33) (neg2 b35)

theorem d3623 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u2x0 (d3473 v h) b95
  have b31 : ¬ v 31 := u4x0 (d3618 v h) b95 b191 (neg2 b86)
  have b96 : ¬ v 96 := u3x0 h.g4.c559 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b61 : ¬ v 61 := u2x0 h.g13.c1905 (neg2 b94)
  have b62 : ¬ v 62 := u2x0 h.g13.c1913 (neg2 b94)
  have b91 : ¬ v 91 := u2x0 h.g13.c1995 (neg2 b94)
  have b6 : v 6 := u2x1 (d3313 v h) (neg2 b94)
  have b186 : ¬ v 186 := u2x0 h.g8.c1155 (neg2 b70)
  have b190 : ¬ v 190 := u2x0 h.g8.c1200 (neg2 b70)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b152 : ¬ v 152 := u3x0 h.g6.c954 (neg2 b70) b17
  have b100 : ¬ v 100 := u4x0 (d3622 v h) b95 b191 (neg2 b86)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : ¬ v 24 := u11x0 (d3529 v h) (neg2 b2) (neg2 b15) (neg2 b16) (neg2 b90) (neg2 b5) (neg2 b6) (neg2 b78) b186 (neg2 b3) (neg2 b86)
  have b153 : ¬ v 153 := u3x0 h.g6.c962 (neg2 b78) b24
  have b118 : ¬ v 118 := u3x0 h.g5.c734 (neg2 b78) b24
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d3624 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 5 ∨ ¬ v 100 ∨ ¬ v 31 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b8 : v 8 := u3x0 (d3609 v h) b191 (neg2 b86)
  have b95 : v 95 := u3x0 (d3623 v h) b191 (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b6 : ¬ v 6 := u4x0 h.g1.c180 (neg2 b8) (neg2 b31) (neg2 b32)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b178 : ¬ v 178 := u3x0 h.g8.c1131 (neg2 b115) b5
  have b188 : ¬ v 188 := u3x0 h.g8.c1176 (neg2 b115) b6
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b157 : ¬ v 157 := u4x2 (d2409 v h) (neg2 b90) (neg2 b179) (neg2 b51)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b15 : v 15 := u3x2 h.g6.c899 (neg2 b143) (neg2 b77)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b18 : ¬ v 18 := u4x3 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b15)
  have b46 : ¬ v 46 := u4x3 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b45)
  have b158 : ¬ v 158 := u3x0 h.g7.c992 (neg2 b77) b18
  have b88 : ¬ v 88 := u3x1 h.g4.c601 (neg2 b100) b46
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b80 : ¬ v 80 := u10x0 (d3560 v h) b197 (neg2 b145) (neg2 b192) (neg2 b31) (neg2 b51) b222 b194 (neg2 b100) (neg2 b95)
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b247 : v 247 := u5x1 (d3214 v h) b80 (neg2 b86) (neg2 b51) b29
  have b119 : v 119 := u3x1 (d3072 v h) (neg2 b115) b118
  have b33 : v 33 := u6x0 (d3092 v h) b128 b198 b201 (neg2 b247) (neg2 b86)
  have b24 : v 24 := u3x2 h.g5.c741 (neg2 b119) (neg2 b85)
  exact u4x4 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31) (neg2 b33)

theorem d3625 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 100 ∨ ¬ v 31 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b8 : v 8 := u3x0 (d3609 v h) b191 (neg2 b86)
  have b95 : v 95 := u3x0 (d3623 v h) b191 (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b6 : ¬ v 6 := u4x0 h.g1.c180 (neg2 b8) (neg2 b31) (neg2 b32)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b242 : ¬ v 242 := u2x0 h.g11.c1714 (neg2 b69)
  have b210 : ¬ v 210 := u2x0 h.g10.c1408 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b192 : ¬ v 192 := u6x0 (d3624 v h) b5 (neg2 b100) (neg2 b31) b191 (neg2 b86)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b179 : ¬ v 179 := u3x0 h.g8.c1138 (neg2 b150) b5
  have b189 : ¬ v 189 := u3x0 h.g8.c1183 (neg2 b150) b6
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b15 : v 15 := u3x2 h.g5.c671 (neg2 b108) (neg2 b77)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b18 : ¬ v 18 := u4x3 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b15)
  have b39 : ¬ v 39 := u4x3 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b38)
  have b123 : ¬ v 123 := u3x0 h.g5.c764 (neg2 b77) b18
  have b155 : ¬ v 155 := u3x1 h.g9.c1229 (neg2 b193) b18
  have b87 : ¬ v 87 := u3x1 h.g4.c600 (neg2 b100) b39
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b113 : v 113 := u3x2 (d3071 v h) (neg2 b110) b114
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b16 : v 16 := u3x2 h.g5.c702 (neg2 b113) (neg2 b77)
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b81 : ¬ v 81 := u5x0 (d3502 v h) (neg2 b113) (neg2 b108) (neg2 b15) (neg2 b16)
  have b211 : ¬ v 211 := u3x0 h.g10.c1425 (neg2 b55) b18
  have b153 : ¬ v 153 := u2x0 h.g6.c958 b81
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b154 : v 154 := u4x1 (d2467 v h) b152 (neg2 b150) b153
  have b170 : ¬ v 170 := u5x0 (d2253 v h) b173 (neg2 b16) (neg2 b193) (neg2 b90)
  have b17 : v 17 := u3x2 h.g10.c1438 (neg2 b213) (neg2 b150)
  have b24 : v 24 := u3x0 (d2370 v h) (neg2 b154) (neg2 b95)
  have b25 : ¬ v 25 := u5x2 (d2858 v h) (neg2 b154) (neg2 b86) (neg2 b32) (neg2 b85)
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b22 : ¬ v 22 := u4x2 h.g2.c233 (neg2 b15) (neg2 b17) (neg2 b24)
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  exact u5x5 h.g11.c1711 (neg2 b85) b242 b243 b244 b245

theorem d3626 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 31 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b95 : v 95 := u3x0 (d3623 v h) b191 (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b8 : v 8 := u3x0 (d3609 v h) b191 (neg2 b86)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b6 : ¬ v 6 := u4x0 h.g1.c180 (neg2 b8) (neg2 b31) (neg2 b32)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b5 : v 5 := u5x0 (d3625 v h) (neg2 b100) (neg2 b31) b191 (neg2 b86)
  have b24 : ¬ v 24 := u8x0 (d3570 v h) (neg2 b5) (neg2 b31) (neg2 b90) (neg2 b100) (neg2 b95) b191 (neg2 b86)
  have b80 : ¬ v 80 := u8x0 (d3571 v h) (neg2 b5) (neg2 b31) (neg2 b90) (neg2 b100) (neg2 b95) b191 (neg2 b86)
  have b154 : ¬ v 154 := u3x1 (d2370 v h) b24 (neg2 b95)
  have b119 : ¬ v 119 := u3x0 h.g5.c741 (neg2 b85) b24
  have b148 : v 148 := u9x3 (d3216 v h) b80 (neg2 b60) (neg2 b90) (neg2 b95) (neg2 b104) (neg2 b31) (neg2 b51) b29
  have b17 : v 17 := u7x4 (d3105 v h) b191 b152 b154 (neg2 b77) b119 b190
  have b16 : v 16 := u3x2 h.g6.c930 (neg2 b148) (neg2 b77)
  exact u4x4 h.g0.c28 (neg2 b2) (neg2 b5) (neg2 b16) (neg2 b17)

theorem d3627 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 31 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u3x0 (d3623 v h) b191 (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b100 : ¬ v 100 := u4x0 (d3626 v h) (neg2 b31) b191 (neg2 b86)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b195 : ¬ v 195 := u5x0 (d3604 v h) b190 (neg2 b99) (neg2 b95) b191
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b123 : ¬ v 123 := u3x0 (d3599 v h) (neg2 b99) (neg2 b95)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b8 : v 8 := u3x0 (d3609 v h) b191 (neg2 b86)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b30 : ¬ v 30 := u4x2 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b31)
  have b32 : ¬ v 32 := u4x3 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b31)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b157 : v 157 := u7x3 (d3605 v h) b32 b195 b123 b194 b158 (neg2 b86)
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b2 : ¬ v 2 := u4x0 h.g0.c29 (neg2 b7) (neg2 b16) (neg2 b18)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b147 : ¬ v 147 := u3x0 h.g6.c921 (neg2 b51) b2
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  exact u4x4 (d2466 v h) b148 (neg2 b145) b149 b147

theorem d3628 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b95 : v 95 := u3x0 (d3623 v h) b191 (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b8 : v 8 := u3x0 (d3609 v h) b191 (neg2 b86)
  have b100 : ¬ v 100 := u4x0 (d3626 v h) (neg2 b31) b191 (neg2 b86)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b123 : ¬ v 123 := u3x0 (d3599 v h) (neg2 b99) (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b195 : ¬ v 195 := u5x0 (d3604 v h) b190 (neg2 b99) (neg2 b95) b191
  have b91 : ¬ v 91 := u4x0 (d3627 v h) (neg2 b31) b191 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b15 : ¬ v 15 := u4x2 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b18)
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b32 : ¬ v 32 := u4x3 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b29)
  have b79 : ¬ v 79 := u3x1 h.g4.c592 (neg2 b99) b32
  have b157 : v 157 := u7x3 (d3605 v h) b32 b195 b123 b194 b158 (neg2 b86)
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b74 : v 74 := u2x1 h.g7.c981 (neg2 b157)
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b148 : ¬ v 148 := u5x1 (d2324 v h) (neg2 b77) (neg2 b74) (neg2 b104) (neg2 b90)
  have b30 : ¬ v 30 := u5x2 (d3175 v h) (neg2 b74) (neg2 b29) (neg2 b90) (neg2 b60)
  have b16 : ¬ v 16 := u4x2 h.g0.c29 (neg2 b2) (neg2 b7) (neg2 b18)
  have b113 : v 113 := u6x2 (d3280 v h) b30 b148 (neg2 b86) (neg2 b90) b186
  exact u3x3 h.g5.c702 (neg2 b113) (neg2 b77) b16

theorem d3629 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 51 ∨ ¬ v 91 ∨ ¬ v 100 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b95 : v 95 := u3x0 (d3623 v h) b191 (neg2 b86)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b31 : ¬ v 31 := u3x0 (d3628 v h) b191 (neg2 b86)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b118 : ¬ v 118 := u3x0 (d3535 v h) (neg2 b91) (neg2 b95)
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b144 : ¬ v 144 := u5x0 (d3542 v h) (neg2 b43) (neg2 b32) (neg2 b100) (neg2 b86)
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b29 : ¬ v 29 := u10x0 (d3545 v h) (neg2 b178) (neg2 b43) (neg2 b150) b31 (neg2 b51) (neg2 b91) (neg2 b100) (neg2 b95) (neg2 b86)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  exact u3x3 h.g5.c680 (neg2 b109) (neg2 b86) b29

theorem d3630 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 3 ∨ v 7 ∨ ¬ v 193 ∨ ¬ v 51 ∨ ¬ v 76 ∨ ¬ v 100 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b8 : v 8 := u3x0 (d3609 v h) b191 (neg2 b86)
  have b95 : v 95 := u3x0 (d3623 v h) b191 (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b31 : ¬ v 31 := u3x0 (d3628 v h) b191 (neg2 b86)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b249 : ¬ v 249 := u3x0 h.g12.c1781 (neg2 b150) b31
  have b201 : ¬ v 201 := u3x0 h.g9.c1319 (neg2 b150) b31
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b79 : ¬ v 79 := u3x1 h.g4.c552 (neg2 b95) b31
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b45 : ¬ v 45 := u4x3 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g1.c213 (neg2 b3) (neg2 b8) (neg2 b43)
  have b81 : ¬ v 81 := u3x1 h.g4.c554 (neg2 b95) b45
  have b88 : ¬ v 88 := u3x1 h.g4.c601 (neg2 b100) b46
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b197 : ¬ v 197 := u8x0 (d2373 v h) b159 (neg2 b104) (neg2 b100) (neg2 b193) (neg2 b51) (neg2 b6) (neg2 b76)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b120 : ¬ v 120 := u3x1 h.g8.c1132 (neg2 b178) b7
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b35 : v 35 := u3x2 h.g9.c1308 (neg2 b199) (neg2 b58)
  have b28 : v 28 := u3x2 h.g9.c1263 (neg2 b195) (neg2 b58)
  have b33 : v 33 := u3x2 h.g12.c1769 (neg2 b247) (neg2 b56)
  exact u4x4 h.g3.c335 (neg2 b26) (neg2 b28) (neg2 b33) (neg2 b35)

theorem d3631 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 91 ∨ ¬ v 100 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : ¬ v 31 := u3x0 (d3628 v h) b191 (neg2 b86)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b95 : v 95 := u3x0 (d3623 v h) b191 (neg2 b86)
  have b118 : ¬ v 118 := u3x0 (d3535 v h) (neg2 b91) (neg2 b95)
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b8 : v 8 := u3x0 (d3609 v h) b191 (neg2 b86)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b5 : v 5 := u6x1 (d3610 v h) (neg2 b51) b192 b153 b154 b191
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b7 : ¬ v 7 := u4x1 h.g0.c12 (neg2 b5) (neg2 b6) (neg2 b8)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b3 : v 3 := u6x0 (d3629 v h) (neg2 b51) (neg2 b91) (neg2 b100) b191 (neg2 b86)
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b43 : ¬ v 43 := u9x0 (d3630 v h) (neg2 b3) b7 (neg2 b193) (neg2 b51) (neg2 b76) (neg2 b100) b191 (neg2 b86)
  have b60 : ¬ v 60 := u3x0 h.g3.c467 (neg2 b74) b43
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b80 : ¬ v 80 := u5x0 (d3543 v h) (neg2 b2) (neg2 b5) (neg2 b91) (neg2 b95)
  have b108 : v 108 := u8x3 (d3052 v h) (neg2 b61) b144 b118 (neg2 b3) (neg2 b95) (neg2 b91) (neg2 b51)
  exact u2x2 h.g5.c668 (neg2 b108) b80

theorem d3632 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 91 ∨ ¬ v 100 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b190 : ¬ v 190 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b95 : v 95 := u3x0 (d3623 v h) b191 (neg2 b86)
  have b51 : ¬ v 51 := u5x0 (d3631 v h) (neg2 b91) (neg2 b100) b191 (neg2 b86)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b80 : ¬ v 80 := u5x0 (d3543 v h) (neg2 b2) (neg2 b5) (neg2 b91) (neg2 b95)
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b123 : ¬ v 123 := u3x0 (d2551 v h) (neg2 b95) b60
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b31 : ¬ v 31 := u3x0 (d3628 v h) b191 (neg2 b86)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b118 : ¬ v 118 := u3x0 (d3535 v h) (neg2 b91) (neg2 b95)
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b79 : ¬ v 79 := u3x1 h.g4.c552 (neg2 b95) b31
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b152 : v 152 := u7x1 (d3105 v h) b191 b154 (neg2 b77) b17 b119 b190
  have b24 : v 24 := u15x1 (d3558 v h) b190 b192 b31 b128 b248 b244 b17 b196 (neg2 b26) (neg2 b32) (neg2 b85) (neg2 b77) b191 (neg2 b86)
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b186 : ¬ v 186 := u2x0 h.g8.c1159 (neg2 b74)
  exact u14x14 (d3554 v h) b186 b23 b10 b31 b128 b248 b244 b17 b196 (neg2 b91) (neg2 b100) (neg2 b95) b191 (neg2 b86)

theorem d3633 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 245 ∨ ¬ v 175 ∨ ¬ v 55 ∨ v 244 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 85 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inl z))
  have b175 : v 175 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : ¬ v 25 := u4x3 h.g1.c159 (neg2 b6) (neg2 b8) (neg2 b24)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b242 : ¬ v 242 := u3x0 h.g12.c1720 (neg2 b175) b22
  exact u5x5 h.g11.c1711 (neg2 b85) b242 b243 b244 b245

theorem d3634 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 100 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b95 : v 95 := u3x0 (d3623 v h) b191 (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b31 : ¬ v 31 := u3x0 (d3628 v h) b191 (neg2 b86)
  have b79 : ¬ v 79 := u3x1 h.g4.c552 (neg2 b95) b31
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b8 : v 8 := u3x0 (d3609 v h) b191 (neg2 b86)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b51 : ¬ v 51 := u5x0 (d3631 v h) (neg2 b91) (neg2 b100) b191 (neg2 b86)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b18 : ¬ v 18 := u4x3 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b15)
  have b173 : ¬ v 173 := u5x0 (d2996 v h) (neg2 b3) (neg2 b15) (neg2 b76) (neg2 b77)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b190 : v 190 := u5x0 (d3632 v h) (neg2 b91) (neg2 b100) b191 (neg2 b86)
  have b181 : v 181 := u2x1 h.g8.c1197 (neg2 b190)
  have b74 : ¬ v 74 := u2x1 h.g8.c1204 (neg2 b190)
  have b179 : ¬ v 179 := u4x2 h.g13.c1908 (neg2 b61) (neg2 b95) (neg2 b190)
  have b177 : ¬ v 177 := u4x2 h.g13.c1906 (neg2 b61) (neg2 b95) (neg2 b190)
  have b186 : v 186 := u4x1 (d3557 v h) (neg2 b190) (neg2 b91) (neg2 b95)
  have b182 : ¬ v 182 := u3x1 h.g8.c1207 (neg2 b190) b18
  have b246 : ¬ v 246 := u3x0 h.g12.c1759 (neg2 b181) b31
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b176 : v 176 := u4x0 h.g7.c1106 b177 b178 b179
  have b55 : v 55 := u2x1 h.g9.c1233 b182
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b175 : v 175 := u2x1 h.g7.c1107 (neg2 b176)
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b24 : ¬ v 24 := u9x0 (d3633 v h) b245 (neg2 b175) (neg2 b55) b244 (neg2 b3) (neg2 b6) (neg2 b85) (neg2 b8)
  have b242 : ¬ v 242 := u3x0 h.g12.c1722 (neg2 b181) b24
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  have b33 : ¬ v 33 := u4x3 h.g3.c331 (neg2 b25) (neg2 b26) (neg2 b32)
  have b10 : ¬ v 10 := u4x1 h.g1.c163 (neg2 b8) (neg2 b25) (neg2 b26)
  have b56 : ¬ v 56 := u3x1 h.g12.c1769 (neg2 b247) b33
  have b183 : ¬ v 183 := u3x1 h.g8.c1163 (neg2 b186) b10
  exact u2x2 h.g9.c1278 b183 b56

theorem d3635 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 100 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b91 : ¬ v 91 := u4x0 (d3634 v h) (neg2 b100) b191 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b8 : v 8 := u3x0 (d3609 v h) b191 (neg2 b86)
  have b95 : v 95 := u3x0 (d3623 v h) b191 (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b246 : ¬ v 246 := u2x0 h.g12.c1751 (neg2 b69)
  have b242 : ¬ v 242 := u2x0 h.g11.c1714 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b31 : ¬ v 31 := u3x0 (d3628 v h) b191 (neg2 b86)
  have b17 : v 17 := u7x0 (d3591 v h) b31 (neg2 b90) (neg2 b100) (neg2 b95) b191 (neg2 b86)
  have b24 : ¬ v 24 := u8x0 (d3577 v h) b5 b31 (neg2 b90) (neg2 b100) (neg2 b95) b191 (neg2 b86)
  have b150 : ¬ v 150 := u14x0 (d3585 v h) b24 (neg2 b17) b5 b31 (neg2 b51) b246 b242 b198 b194 b176 (neg2 b100) (neg2 b95) (neg2 b86)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b178 : ¬ v 178 := u3x0 h.g8.c1131 (neg2 b115) b5
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  exact u9x9 (d3620 v h) (neg2 b115) b249 b201 (neg2 b100) b246 b198 b194 b31 (neg2 b86)

theorem d3636 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u3x0 (d3623 v h) b191 (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b31 : ¬ v 31 := u3x0 (d3628 v h) b191 (neg2 b86)
  have b79 : ¬ v 79 := u3x1 h.g4.c552 (neg2 b95) b31
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b8 : v 8 := u3x0 (d3609 v h) b191 (neg2 b86)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b91 : ¬ v 91 := u4x0 (d3634 v h) (neg2 b100) b191 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b17 : v 17 := u7x0 (d3591 v h) b31 (neg2 b90) (neg2 b100) (neg2 b95) b191 (neg2 b86)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b246 : ¬ v 246 := u2x0 h.g12.c1751 (neg2 b69)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b5 : v 5 := u4x0 (d3635 v h) (neg2 b100) b191 (neg2 b86)
  have b16 : ¬ v 16 := u4x2 h.g0.c28 (neg2 b2) (neg2 b5) (neg2 b17)
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b179 : ¬ v 179 := u7x0 (d3592 v h) b16 (neg2 b17) (neg2 b90) (neg2 b100) (neg2 b95) (neg2 b86)
  have b30 : v 30 := u6x0 (d3280 v h) b148 b113 (neg2 b86) (neg2 b90) b186
  have b23 : v 23 := u7x0 (d3362 v h) b187 (neg2 b85) b113 b148 b147 b186
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b7 : ¬ v 7 := u4x1 h.g0.c71 (neg2 b2) (neg2 b30) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g2.c324 (neg2 b23) (neg2 b26) (neg2 b30)
  have b25 : ¬ v 25 := u4x1 h.g2.c323 (neg2 b23) (neg2 b30) (neg2 b32)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b120 : ¬ v 120 := u3x1 h.g8.c1132 (neg2 b178) b7
  have b157 : ¬ v 157 := u3x0 h.g7.c983 (neg2 b51) b7
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b15 : v 15 := u3x2 h.g5.c671 (neg2 b108) (neg2 b77)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b18 : ¬ v 18 := u4x3 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b15)
  have b37 : ¬ v 37 := u4x2 h.g0.c91 (neg2 b2) (neg2 b5) (neg2 b38)
  have b158 : ¬ v 158 := u3x0 h.g7.c992 (neg2 b77) b18
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b211 : ¬ v 211 := u3x0 h.g10.c1425 (neg2 b55) b18
  have b87 : v 87 := u5x0 (d3213 v h) b211 (neg2 b77) (neg2 b51) b16
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b149 : ¬ v 149 := u3x0 h.g6.c940 (neg2 b87) b37
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b192 : ¬ v 192 := u3x0 h.g8.c1221 (neg2 b110) b16
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b19 : ¬ v 19 := u4x1 h.g2.c286 (neg2 b17) (neg2 b38) (neg2 b40)
  have b201 : ¬ v 201 := u3x0 h.g9.c1319 (neg2 b150) b31
  have b249 : ¬ v 249 := u3x0 h.g12.c1781 (neg2 b150) b31
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b247 : ¬ v 247 := u6x4 (d3092 v h) b33 b128 b198 b201 (neg2 b86)
  exact u5x5 h.g12.c1748 (neg2 b86) b246 b247 b248 b249

theorem d3637 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 99 ∨ v 119 ∨ v 154 ∨ ¬ v 95 ∨ ¬ v 8 ∨ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b152 : v 152 := u7x0 (d3608 v h) b119 b154 b190 (neg2 b99) (neg2 b95) b191
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b255 : ¬ v 255 := u2x0 h.g12.c1839 (neg2 b74)
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b118 : ¬ v 118 := u3x0 (d3535 v h) (neg2 b91) (neg2 b95)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b196 : ¬ v 196 := u4x3 h.g13.c2091 (neg2 b95) (neg2 b99) (neg2 b193)
  have b88 : ¬ v 88 := u4x0 (d2475 v h) b255 b256 b254
  have b159 : v 159 := u13x3 (d3430 v h) b191 b196 b192 b194 (neg2 b8) (neg2 b51) (neg2 b99) b119 b154 b190 (neg2 b6) (neg2 b95)
  exact u2x2 h.g7.c996 (neg2 b159) b88

theorem d3638 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b191 : ¬ v 191 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b8 : v 8 := u3x0 (d3609 v h) b191 (neg2 b86)
  have b95 : v 95 := u3x0 (d3623 v h) b191 (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b31 : ¬ v 31 := u3x0 (d3628 v h) b191 (neg2 b86)
  have b79 : ¬ v 79 := u3x1 h.g4.c552 (neg2 b95) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b100 : ¬ v 100 := u3x0 (d3636 v h) b191 (neg2 b86)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b152 : v 152 := u7x0 (d3608 v h) b119 b154 b190 (neg2 b99) (neg2 b95) b191
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b5 : v 5 := u3x2 h.g6.c952 (neg2 b152) (neg2 b51)
  have b91 : ¬ v 91 := u8x0 (d3637 v h) (neg2 b51) (neg2 b99) b119 b154 (neg2 b95) (neg2 b8) b191
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b148 : ¬ v 148 := u5x1 (d2324 v h) (neg2 b77) (neg2 b74) (neg2 b104) (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b6 : v 6 := u3x2 h.g6.c953 (neg2 b152) (neg2 b69)
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b113 : ¬ v 113 := u3x0 h.g5.c703 (neg2 b78) b23
  have b29 : v 29 := u5x1 (d2651 v h) b22 (neg2 b90) (neg2 b86) (neg2 b78)
  have b30 : v 30 := u6x0 (d3280 v h) b148 b113 (neg2 b86) (neg2 b90) b186
  exact u5x5 (d3175 v h) (neg2 b74) (neg2 b29) (neg2 b30) (neg2 b90) (neg2 b60)

theorem d3639 (v : Nat → Prop) (h : Inputs v) : v 244 ∨ ¬ v 4 ∨ ¬ v 2 ∨ v 243 ∨ v 157 ∨ v 81 ∨ ¬ v 209 ∨ v 196 ∨ ¬ v 51 ∨ v 25 ∨ v 194 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : ¬ v 244 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b172 : v 172 := u9x4 (d3515 v h) b81 b244 b25 b196 b157 b242 b194 (neg2 b85)
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b13 : v 13 := u3x2 h.g7.c1077 (neg2 b172) (neg2 b51)
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b14 : ¬ v 14 := u4x3 h.g0.c11 (neg2 b2) (neg2 b13) (neg2 b4)
  exact u3x3 h.g10.c1404 (neg2 b209) (neg2 b170) b14

theorem d3640 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 60 ∨ v 8 ∨ ¬ v 51 ∨ ¬ v 76 ∨ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b94 : ¬ v 94 := u2x0 h.g4.c541 (neg2 b54)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b226 : ¬ v 226 := u2x0 h.g11.c1556 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b114 : ¬ v 114 := u5x0 (d3538 v h) (neg2 b24) (neg2 b31) (neg2 b85) (neg2 b86)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b194 : ¬ v 194 := u4x3 h.g13.c2095 (neg2 b96) (neg2 b100) (neg2 b191)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b3 : v 3 := u2x0 (d3473 v h) b95
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b155 : ¬ v 155 := u3x1 h.g10.c1402 (neg2 b209) b8
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b74 : v 74 := u2x1 h.g7.c1043 (neg2 b167)
  have b11 : v 11 := u3x2 h.g7.c1045 (neg2 b167) (neg2 b51)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b227 : ¬ v 227 := u2x0 h.g11.c1570 (neg2 b74)
  have b140 : ¬ v 140 := u9x1 (d3573 v h) (neg2 b74) b228 b226 b142 (neg2 b60) (neg2 b32) (neg2 b100) (neg2 b86)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b81 : ¬ v 81 := u4x3 (d2473 v h) b227 b228 b226
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b157 : ¬ v 157 := u2x0 h.g7.c982 (neg2 b55)
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b148 : ¬ v 148 := u2x0 h.g6.c927 b81
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b189 : ¬ v 189 := u6x0 (d3143 v h) b148 (neg2 b11) (neg2 b209) b149 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b2 : v 2 := u3x2 h.g8.c1130 (neg2 b178) (neg2 b110)
  have b113 : v 113 := u3x2 (d3071 v h) (neg2 b110) b114
  have b4 : v 4 := u3x2 h.g5.c701 (neg2 b113) (neg2 b76)
  have b244 : v 244 := u12x0 (d3639 v h) (neg2 b4) (neg2 b2) b243 b157 b81 (neg2 b209) b196 (neg2 b51) b25 b194 (neg2 b85)
  have b23 : v 23 := u3x2 h.g12.c1736 (neg2 b244) (neg2 b110)
  have b22 : v 22 := u3x2 h.g12.c1735 (neg2 b244) (neg2 b105)
  exact u4x4 h.g1.c148 (neg2 b3) (neg2 b4) (neg2 b22) (neg2 b23)

theorem d3641 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 196 ∨ v 8 ∨ ¬ v 51 ∨ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b94 : ¬ v 94 := u2x0 h.g4.c541 (neg2 b54)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b194 : ¬ v 194 := u4x3 h.g13.c2095 (neg2 b96) (neg2 b100) (neg2 b191)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b3 : v 3 := u2x0 (d3473 v h) b95
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b55 : ¬ v 55 := u3x1 h.g10.c1388 (neg2 b207) b8
  have b6 : v 6 := u3x2 h.g10.c1387 (neg2 b207) (neg2 b54)
  have b167 : ¬ v 167 := u2x0 h.g7.c1044 (neg2 b57)
  have b20 : v 20 := u3x2 h.g8.c1217 (neg2 b191) (neg2 b57)
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b34 : ¬ v 34 := u4x3 h.g2.c269 (neg2 b18) (neg2 b20) (neg2 b32)
  have b201 : v 201 := u6x1 (d3425 v h) (neg2 b51) b196 b195 (neg2 b100) (neg2 b104)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b247 : ¬ v 247 := u3x0 h.g12.c1770 (neg2 b57) b34
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b80 : v 80 := u5x0 (d3214 v h) b247 (neg2 b86) (neg2 b51) b29
  have b38 : ¬ v 38 := u12x0 (d2341 v h) (neg2 b155) (neg2 b26) (neg2 b160) (neg2 b18) (neg2 b80) (neg2 b24) (neg2 b19) (neg2 b31) (neg2 b32) b88 (neg2 b51)
  have b223 : v 223 := u4x0 (d2472 v h) b225 (neg2 b80) b222
  exact u3x3 h.g11.c1535 (neg2 b223) (neg2 b54) b38

theorem d3642 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 51 ∨ v 144 ∨ v 109 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  exact u4x4 h.g7.c1106 b176 b177 b178 b179

theorem d3643 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 60 ∨ ¬ v 51 ∨ ¬ v 76 ∨ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b94 : ¬ v 94 := u2x0 h.g4.c541 (neg2 b54)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b209 : ¬ v 209 := u7x0 (d3640 v h) (neg2 b60) b8 (neg2 b51) (neg2 b76) b95 (neg2 b86)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  exact u6x6 (d3641 v h) (neg2 b207) b196 b8 (neg2 b51) b95 (neg2 b86)

theorem d3644 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 91 ∨ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b94 : ¬ v 94 := u2x0 h.g4.c541 (neg2 b54)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b239 : ¬ v 239 := u3x0 h.g11.c1693 (neg2 b54) b17
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b198 : ¬ v 198 := u4x3 h.g13.c2125 (neg2 b96) (neg2 b104) (neg2 b191)
  have b3 : v 3 := u2x0 (d3473 v h) b95
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b226 : ¬ v 226 := u2x0 h.g11.c1556 (neg2 b51)
  have b238 : ¬ v 238 := u2x0 h.g11.c1676 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b75 : ¬ v 75 := u4x0 (d3642 v h) (neg2 b51) b144 b109
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b8 : v 8 := u6x0 (d3643 v h) (neg2 b60) (neg2 b51) (neg2 b76) b95 (neg2 b86)
  have b6 : ¬ v 6 := u4x0 h.g1.c180 (neg2 b8) (neg2 b31) (neg2 b32)
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b15 : ¬ v 15 := u4x2 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g1.c142 (neg2 b8) (neg2 b18) (neg2 b19)
  have b207 : ¬ v 207 := u3x0 h.g10.c1387 (neg2 b54) b6
  have b128 : ¬ v 128 := u3x0 h.g5.c794 (neg2 b76) b10
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b160 : ¬ v 160 := u3x1 h.g10.c1403 (neg2 b209) b10
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b74 : v 74 := u2x1 h.g7.c1043 (neg2 b167)
  have b247 : ¬ v 247 := u6x4 (d3092 v h) b33 b128 b198 b201 (neg2 b86)
  have b140 : ¬ v 140 := u9x1 (d3573 v h) (neg2 b74) b228 b226 b142 (neg2 b60) (neg2 b32) (neg2 b100) (neg2 b86)
  have b80 : v 80 := u5x0 (d3214 v h) b247 (neg2 b86) (neg2 b51) b29
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b240 : ¬ v 240 := u3x0 h.g11.c1698 (neg2 b105) b15
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b241 : v 241 := u5x4 h.g11.c1674 (neg2 b84) b238 b239 b240
  have b34 : v 34 := u3x2 h.g12.c1784 (neg2 b249) (neg2 b165)
  have b20 : v 20 := u5x0 (d2330 v h) (neg2 b241) (neg2 b191) (neg2 b80) b222
  exact u4x4 h.g2.c269 (neg2 b18) (neg2 b20) (neg2 b32) (neg2 b34)

theorem d3645 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 177 ∨ v 178 ∨ v 169 := by
  apply Classical.byContradiction
  intro rejected
  have b205 : v 205 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b165 : v 165 := u2x1 h.g10.c1361 (neg2 b205)
  have b140 : ¬ v 140 := u3x1 h.g10.c1362 (neg2 b205) b1
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b74 : v 74 := u2x1 h.g7.c1043 (neg2 b167)
  have b176 : v 176 := u4x0 h.g7.c1106 b177 b178 b179
  exact u2x2 h.g7.c1114 (neg2 b176) (neg2 b74)

theorem d3646 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 207 ∨ v 8 ∨ ¬ v 76 ∨ ¬ v 96 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b203 : v 203 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b57 : v 57 := u2x1 h.g9.c1346 (neg2 b203)
  have b5 : v 5 := u3x2 h.g9.c1350 (neg2 b203) (neg2 b54)
  have b167 : ¬ v 167 := u2x0 h.g7.c1044 (neg2 b57)
  have b7 : ¬ v 7 := u4x1 h.g0.c75 (neg2 b5) (neg2 b31) (neg2 b32)
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b55 : ¬ v 55 := u3x1 h.g9.c1351 (neg2 b203) b7
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  have b206 : v 206 := u5x1 h.g10.c1368 (neg2 b76) b207 b208 b209
  exact u3x3 h.g10.c1380 (neg2 b206) (neg2 b182) b8

theorem d3647 (v : Nat → Prop) (h : Inputs v) : v 177 ∨ v 203 ∨ v 178 ∨ ¬ v 75 ∨ ¬ v 96 := by
  apply Classical.byContradiction
  intro rejected
  have b177 : ¬ v 177 := fun z => rejected (Or.inl z)
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b204 : ¬ v 204 := u2x0 h.g10.c1354 b130
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b205 : ¬ v 205 := u4x0 (d3645 v h) b177 b178 b169
  have b202 : v 202 := u5x1 h.g9.c1331 (neg2 b75) b203 b204 b205
  have b74 : ¬ v 74 := u2x1 h.g9.c1339 (neg2 b202)
  have b175 : ¬ v 175 := u3x1 h.g9.c1340 (neg2 b202) b1
  have b142 : ¬ v 142 := u2x0 h.g6.c888 b74
  have b176 : ¬ v 176 := u2x0 h.g7.c1107 b175
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  exact u2x2 h.g8.c1136 (neg2 b179) b140

theorem d3648 (v : Nat → Prop) (h : Inputs v) : v 207 ∨ v 8 ∨ v 178 ∨ ¬ v 75 ∨ ¬ v 76 ∨ ¬ v 96 ∨ ¬ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : ¬ v 207 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : v 191 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b194 : ¬ v 194 := u4x3 h.g13.c2095 (neg2 b96) (neg2 b100) (neg2 b191)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b203 : ¬ v 203 := u6x0 (d3646 v h) b207 b8 (neg2 b76) (neg2 b96) (neg2 b54)
  have b177 : v 177 := u5x0 (d3647 v h) b203 b178 (neg2 b75) (neg2 b96)
  have b52 : v 52 := u2x1 h.g8.c1121 (neg2 b177)
  have b5 : v 5 := u3x2 h.g8.c1124 (neg2 b177) (neg2 b54)
  have b15 : v 15 := u3x2 h.g8.c1213 (neg2 b191) (neg2 b52)
  have b7 : ¬ v 7 := u4x1 h.g0.c75 (neg2 b5) (neg2 b31) (neg2 b32)
  have b22 : ¬ v 22 := u3x2 (d2864 v h) (neg2 b96) (neg2 b15)
  have b55 : ¬ v 55 := u3x1 h.g8.c1125 (neg2 b177) b7
  have b195 : ¬ v 195 := u3x0 h.g9.c1258 (neg2 b52) b22
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b206 : ¬ v 206 := u3x0 h.g10.c1380 (neg2 b182) b8
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  exact u3x3 h.g10.c1402 (neg2 b209) (neg2 b155) b8

theorem d3649 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 178 ∨ ¬ v 75 ∨ ¬ v 96 ∨ ¬ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b177 : ¬ v 177 := u3x0 h.g8.c1124 (neg2 b54) b5
  have b203 : ¬ v 203 := u3x0 h.g9.c1350 (neg2 b54) b5
  exact u5x5 (d3647 v h) b177 b203 b178 (neg2 b75) (neg2 b96)

theorem d3650 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 76 ∨ ¬ v 96 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b5 : v 5 := u5x0 (d3649 v h) b178 (neg2 b75) (neg2 b96) (neg2 b54)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b207 : v 207 := u7x0 (d3648 v h) b8 b178 (neg2 b75) (neg2 b76) (neg2 b96) (neg2 b191)
  have b6 : v 6 := u3x2 h.g10.c1387 (neg2 b207) (neg2 b54)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  exact u13x13 (d3490 v h) (neg2 b5) b10 (neg2 b6) (neg2 b2) b208 b129 b169 b149 (neg2 b31) (neg2 b76) b164 b8 (neg2 b86)

theorem d3651 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b94 : ¬ v 94 := u2x0 h.g4.c541 (neg2 b54)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b3 : v 3 := u2x0 (d3473 v h) b95
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b51 : ¬ v 51 := u4x0 (d3644 v h) (neg2 b91) b95 (neg2 b86)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b5 : v 5 := u5x0 (d3649 v h) b178 (neg2 b75) (neg2 b96) (neg2 b54)
  have b9 : ¬ v 9 := u4x1 h.g0.c55 (neg2 b5) (neg2 b24) (neg2 b26)
  have b8 : v 8 := u6x0 (d3650 v h) (neg2 b75) (neg2 b2) (neg2 b76) (neg2 b96) (neg2 b86)
  have b6 : ¬ v 6 := u4x0 h.g1.c180 (neg2 b8) (neg2 b31) (neg2 b32)
  have b15 : ¬ v 15 := u4x2 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g1.c142 (neg2 b8) (neg2 b18) (neg2 b19)
  have b207 : ¬ v 207 := u3x0 h.g10.c1387 (neg2 b54) b6
  have b52 : ¬ v 52 := u3x1 h.g8.c1213 (neg2 b191) b15
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b203 : v 203 := u5x1 (d3647 v h) b177 b178 (neg2 b75) (neg2 b96)
  have b57 : v 57 := u2x1 h.g9.c1346 (neg2 b203)
  have b56 : ¬ v 56 := u3x1 h.g10.c1352 (neg2 b203) b9
  have b167 : ¬ v 167 := u2x0 h.g7.c1044 (neg2 b57)
  have b183 : v 183 := u2x0 h.g9.c1278 b56
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b206 : ¬ v 206 := u3x0 h.g10.c1381 (neg2 b183) b10
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  exact u5x5 h.g10.c1368 (neg2 b76) b206 b207 b208 b209

theorem d3652 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 178 ∨ ¬ v 51 ∨ ¬ v 69 ∨ v 239 ∨ ¬ v 96 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b238 : ¬ v 238 := u2x0 h.g11.c1677 (neg2 b69)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b193 : v 193 := u8x1 (d2485 v h) (neg2 b178) (neg2 b96) (neg2 b85) (neg2 b69) (neg2 b31) (neg2 b29) (neg2 b51)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b240 : ¬ v 240 := u3x0 h.g11.c1698 (neg2 b105) b15
  have b241 : ¬ v 241 := u3x0 h.g11.c1707 (neg2 b150) b17
  exact u5x5 h.g11.c1674 (neg2 b84) b238 b239 b240 b241

theorem d3653 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 196 ∨ ¬ v 241 ∨ ¬ v 178 ∨ v 157 ∨ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b94 : ¬ v 94 := u2x0 h.g4.c541 (neg2 b54)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b91 : ¬ v 91 := u3x0 (d3651 v h) b95 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b20 : v 20 := u5x0 (d2330 v h) (neg2 b241) (neg2 b191) (neg2 b80) b222
  have b34 : ¬ v 34 := u4x3 h.g2.c269 (neg2 b18) (neg2 b20) (neg2 b32)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b27 : ¬ v 27 := u4x3 h.g2.c250 (neg2 b19) (neg2 b20) (neg2 b26)
  have b170 : v 170 := u2x1 h.g11.c1704 (neg2 b241)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b239 : ¬ v 239 := u3x0 h.g11.c1693 (neg2 b54) b17
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b29 : ¬ v 29 := u6x0 (d3652 v h) (neg2 b178) (neg2 b51) (neg2 b69) b239 (neg2 b96)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b246 : ¬ v 246 := u2x0 h.g12.c1751 (neg2 b69)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b194 : ¬ v 194 := u4x3 h.g13.c2095 (neg2 b96) (neg2 b100) (neg2 b191)
  have b158 : ¬ v 158 := u2x0 h.g7.c989 b81
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b58 : ¬ v 58 := u2x1 h.g7.c1076 (neg2 b172)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b57 : ¬ v 57 := u3x1 h.g9.c1262 (neg2 b195) b27
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b225 : v 225 := u7x2 (d2338 v h) b57 b34 b33 b29 (neg2 b86) (neg2 b90)
  have b165 : ¬ v 165 := u3x1 h.g12.c1784 (neg2 b249) b34
  exact u2x2 h.g11.c1547 (neg2 b225) b165

theorem d3654 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 193 ∨ ¬ v 108 ∨ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b108 : v 108 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b91 : ¬ v 91 := u3x0 (d3651 v h) b95 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b226 : ¬ v 226 := u2x0 h.g11.c1557 (neg2 b69)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b94 : ¬ v 94 := u2x0 h.g4.c541 (neg2 b54)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b43 : v 43 := u3x2 h.g5.c674 (neg2 b108) (neg2 b81)
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b45 : v 45 := u3x2 h.g11.c1573 (neg2 b227) (neg2 b54)
  have b47 : ¬ v 47 := u4x3 h.g3.c370 (neg2 b24) (neg2 b26) (neg2 b45)
  exact u15x15 (d2339 v h) b193 (neg2 b26) (neg2 b24) (neg2 b18) (neg2 b32) (neg2 b85) (neg2 b19) (neg2 b31) (neg2 b84) (neg2 b45) (neg2 b43) b88 b47 (neg2 b86) (neg2 b90)

theorem d3655 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ ¬ v 178 ∨ v 8 ∨ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b94 : ¬ v 94 := u2x0 h.g4.c541 (neg2 b54)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b91 : ¬ v 91 := u3x0 (d3651 v h) b95 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b157 : ¬ v 157 := u3x0 h.g7.c984 (neg2 b69) b8
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b150 : ¬ v 150 := u3x1 h.g11.c1707 (neg2 b241) b17
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b81 : ¬ v 81 := u5x0 (d3654 v h) b193 (neg2 b108) b95 (neg2 b86)
  have b148 : ¬ v 148 := u2x0 h.g6.c927 b81
  have b196 : v 196 := u7x1 (d3653 v h) b81 (neg2 b241) (neg2 b178) b157 b95 (neg2 b86)
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : ¬ v 188 := u3x0 h.g8.c1177 (neg2 b120) b8
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d3656 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 80 ∨ ¬ v 69 ∨ ¬ v 15 ∨ ¬ v 105 ∨ ¬ v 96 ∨ ¬ v 51 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b243 : ¬ v 243 := u9x0 (d2488 v h) (neg2 b80) (neg2 b15) (neg2 b105) (neg2 b135) (neg2 b96) (neg2 b85) (neg2 b69) (neg2 b51)
  exact u7x7 (d2493 v h) (neg2 b15) b243 (neg2 b105) (neg2 b96) (neg2 b85) (neg2 b69) (neg2 b51)

theorem d3657 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 8 ∨ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b91 : ¬ v 91 := u3x0 (d3651 v h) b95 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b238 : ¬ v 238 := u2x0 h.g11.c1677 (neg2 b69)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b94 : ¬ v 94 := u2x0 h.g4.c541 (neg2 b54)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b239 : ¬ v 239 := u3x0 h.g11.c1693 (neg2 b54) b17
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b241 : ¬ v 241 := u5x0 (d3655 v h) (neg2 b178) b8 b95 (neg2 b86)
  have b240 : v 240 := u5x3 h.g11.c1674 (neg2 b84) b238 b239 b241
  have b135 : v 135 := u2x1 h.g11.c1697 (neg2 b240)
  have b15 : v 15 := u3x2 h.g11.c1698 (neg2 b240) (neg2 b105)
  exact u8x8 (d3656 v h) (neg2 b135) (neg2 b80) (neg2 b69) (neg2 b15) (neg2 b105) (neg2 b96) (neg2 b51) (neg2 b85)

theorem d3658 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b91 : ¬ v 91 := u3x0 (d3651 v h) b95 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b226 : ¬ v 226 := u2x0 h.g11.c1557 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b94 : ¬ v 94 := u2x0 h.g4.c541 (neg2 b54)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b194 : ¬ v 194 := u4x3 h.g13.c2095 (neg2 b96) (neg2 b100) (neg2 b191)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b178 : ¬ v 178 := u4x0 (d3657 v h) b8 b95 (neg2 b86)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b155 : ¬ v 155 := u3x1 h.g8.c1184 (neg2 b189) b8
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b57 : v 57 := u2x1 h.g11.c1569 (neg2 b227)
  have b45 : v 45 := u3x2 h.g11.c1573 (neg2 b227) (neg2 b54)
  have b20 : v 20 := u3x2 h.g8.c1217 (neg2 b191) (neg2 b57)
  have b46 : ¬ v 46 := u4x3 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b45)
  have b27 : ¬ v 27 := u4x3 h.g2.c250 (neg2 b19) (neg2 b20) (neg2 b26)
  have b123 : ¬ v 123 := u3x0 h.g5.c767 (neg2 b81) b46
  have b195 : ¬ v 195 := u3x0 h.g9.c1262 (neg2 b57) b27
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  exact u2x2 h.g9.c1264 (neg2 b196) b120

theorem d3659 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b91 : ¬ v 91 := u3x0 (d3651 v h) b95 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b94 : ¬ v 94 := u2x0 h.g4.c541 (neg2 b54)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b8 : v 8 := u3x0 (d3658 v h) b95 (neg2 b86)
  have b10 : ¬ v 10 := u4x1 h.g1.c142 (neg2 b8) (neg2 b18) (neg2 b19)
  have b162 : ¬ v 162 := u3x0 h.g7.c1015 (neg2 b69) b10
  have b3 : v 3 := u2x0 (d3473 v h) b95
  have b15 : ¬ v 15 := u4x2 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b18)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b238 : ¬ v 238 := u2x0 h.g11.c1677 (neg2 b69)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b239 : ¬ v 239 := u3x0 h.g11.c1693 (neg2 b54) b17
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b198 : ¬ v 198 := u4x3 h.g13.c2125 (neg2 b96) (neg2 b104) (neg2 b191)
  have b194 : ¬ v 194 := u4x3 h.g13.c2095 (neg2 b96) (neg2 b100) (neg2 b191)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b240 : ¬ v 240 := u3x0 h.g11.c1698 (neg2 b105) b15
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b241 : v 241 := u5x4 h.g11.c1674 (neg2 b84) b238 b239 b240
  have b150 : ¬ v 150 := u3x1 h.g11.c1707 (neg2 b241) b17
  have b20 : v 20 := u5x0 (d2330 v h) (neg2 b241) (neg2 b191) (neg2 b80) b222
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b12 : ¬ v 12 := u4x1 h.g1.c143 (neg2 b8) (neg2 b18) (neg2 b20)
  have b34 : ¬ v 34 := u4x3 h.g2.c269 (neg2 b18) (neg2 b20) (neg2 b32)
  have b81 : ¬ v 81 := u5x0 (d3654 v h) b193 (neg2 b108) b95 (neg2 b86)
  have b167 : ¬ v 167 := u3x0 h.g7.c1046 (neg2 b69) b12
  have b163 : ¬ v 163 := u2x0 h.g7.c1020 b81
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b57 : v 57 := u7x0 (d2338 v h) b34 b225 b33 b29 (neg2 b86) (neg2 b90)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  exact u7x7 (d2792 v h) (neg2 b199) (neg2 b57) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194

theorem d3660 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b94 : ¬ v 94 := u2x0 h.g4.c541 (neg2 b54)
  have b3 : v 3 := u2x0 (d3473 v h) b95
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b91 : ¬ v 91 := u3x0 (d3651 v h) b95 (neg2 b86)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b226 : ¬ v 226 := u2x0 h.g11.c1557 (neg2 b69)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b8 : v 8 := u3x0 (d3658 v h) b95 (neg2 b86)
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b105 : ¬ v 105 := u3x0 (d3659 v h) b95 (neg2 b86)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b57 : v 57 := u2x1 h.g11.c1569 (neg2 b227)
  have b20 : v 20 := u3x2 h.g8.c1217 (neg2 b191) (neg2 b57)
  have b34 : v 34 := u7x0 (d2344 v h) (neg2 b57) b29 b249 b33 (neg2 b86) (neg2 b90)
  exact u4x4 h.g2.c269 (neg2 b18) (neg2 b20) (neg2 b32) (neg2 b34)

theorem d3662 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 100 ∨ ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b24 : ¬ v 24 := u4x1 h.g2.c317 (neg2 b22) (neg2 b29) (neg2 b31)
  have b38 : ¬ v 38 := u4x2 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b39)
  have b195 : ¬ v 195 := u3x0 h.g9.c1260 (neg2 b54) b24
  have b80 : ¬ v 80 := u3x1 h.g4.c553 (neg2 b95) b38
  have b251 : ¬ v 251 := u3x0 h.g12.c1804 (neg2 b54) b38
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b200 : ¬ v 200 := u6x0 (d3103 v h) (neg2 b85) b80 (neg2 b86) (neg2 b105) (neg2 b26)
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b170 : v 170 := u2x1 h.g12.c1816 (neg2 b253)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b28 : ¬ v 28 := u4x1 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b35)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  exact u3x3 h.g9.c1277 (neg2 b197) (neg2 b170) b28

theorem d3663 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 212 ∨ ¬ v 15 ∨ v 124 ∨ ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 51 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b18 : ¬ v 18 := u4x1 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  have b17 : ¬ v 17 := u4x1 h.g2.c254 (neg2 b15) (neg2 b29) (neg2 b31)
  have b55 : ¬ v 55 := u3x1 h.g8.c1215 (neg2 b191) b18
  have b123 : ¬ v 123 := u3x0 h.g5.c764 (neg2 b77) b18
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b155 : ¬ v 155 := u3x1 h.g10.c1439 (neg2 b213) b18
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  exact u2x2 h.g9.c1271 (neg2 b197) b155

theorem d3664 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 196 ∨ v 200 ∨ v 248 ∨ ¬ v 38 ∨ ¬ v 80 ∨ ¬ v 15 ∨ ¬ v 100 ∨ ¬ v 32 ∨ ¬ v 31 ∨ v 157 ∨ v 246 ∨ v 242 ∨ v 222 ∨ v 198 ∨ v 194 ∨ ¬ v 105 ∨ ¬ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b191 : v 191 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b39 : ¬ v 39 := u4x3 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b38)
  have b158 : ¬ v 158 := u3x0 h.g7.c995 (neg2 b80) b39
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b40 : ¬ v 40 := u4x3 h.g3.c349 (neg2 b24) (neg2 b26) (neg2 b38)
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b223 : ¬ v 223 := u3x0 h.g11.c1536 (neg2 b55) b39
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  have b160 : ¬ v 160 := u3x1 h.g11.c1552 (neg2 b225) b40
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b244 : v 244 := u14x2 (d3260 v h) (neg2 b199) (neg2 b80) b248 b25 b33 (neg2 b24) (neg2 b100) (neg2 b31) b246 b242 b222 b194 (neg2 b104)
  have b19 : v 19 := u3x2 h.g8.c1216 (neg2 b191) (neg2 b56)
  have b22 : v 22 := u3x2 h.g12.c1735 (neg2 b244) (neg2 b105)
  exact u4x4 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b22) (neg2 b26)

theorem d3665 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 80 ∨ ¬ v 100 ∨ ¬ v 32 ∨ ¬ v 31 ∨ v 157 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b15 : v 15 := u6x0 (d3662 v h) (neg2 b100) (neg2 b32) (neg2 b31) (neg2 b178) (neg2 b86)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b39 : ¬ v 39 := u4x3 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b38)
  have b87 : ¬ v 87 := u3x1 h.g4.c600 (neg2 b100) b39
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b29 : ¬ v 29 := u8x0 (d3663 v h) b212 (neg2 b15) b124 (neg2 b32) (neg2 b31) (neg2 b51) (neg2 b86)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b158 : ¬ v 158 := u3x0 h.g7.c995 (neg2 b80) b39
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b16 : v 16 := u5x4 (d3213 v h) b87 b211 (neg2 b77) (neg2 b51)
  have b165 : v 165 := u2x1 h.g10.c1435 (neg2 b213)
  have b7 : ¬ v 7 := u4x1 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b18)
  have b120 : ¬ v 120 := u3x1 h.g8.c1132 (neg2 b178) b7
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b24 : ¬ v 24 := u18x0 (d3664 v h) b196 b200 b248 (neg2 b38) (neg2 b80) (neg2 b15) (neg2 b100) (neg2 b32) (neg2 b31) b157 b246 b242 b222 b198 b194 (neg2 b105) (neg2 b191)
  have b195 : ¬ v 195 := u3x0 h.g9.c1260 (neg2 b54) b24
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b201 : v 201 := u6x1 (d3425 v h) (neg2 b51) b196 b195 (neg2 b100) (neg2 b104)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b27 : v 27 := u3x2 h.g9.c1276 (neg2 b197) (neg2 b165)
  have b34 : v 34 := u3x2 h.g9.c1321 (neg2 b201) (neg2 b165)
  have b159 : v 159 := u4x2 (d2468 v h) b158 (neg2 b155) b157
  have b25 : ¬ v 25 := u4x0 h.g3.c332 (neg2 b27) (neg2 b32) (neg2 b34)
  exact u3x3 h.g7.c1000 (neg2 b159) (neg2 b85) b25

theorem d3666 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ ¬ v 100 := by
  apply Classical.byContradiction
  intro rejected
  have b159 : v 159 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b88 : v 88 := u2x1 h.g7.c996 (neg2 b159)
  have b25 : v 25 := u3x2 h.g7.c1000 (neg2 b159) (neg2 b85)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  exact u4x4 h.g3.c373 (neg2 b25) (neg2 b26) (neg2 b46) (neg2 b47)

theorem d3667 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 100 ∨ v 157 ∨ v 194 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b159 : ¬ v 159 := u2x0 (d3666 v h) (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b55 : ¬ v 55 := u3x1 h.g8.c1215 (neg2 b191) b18
  have b123 : ¬ v 123 := u3x0 h.g5.c764 (neg2 b77) b18
  have b158 : ¬ v 158 := u3x0 h.g7.c992 (neg2 b77) b18
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d3668 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 32 ∨ ¬ v 31 ∨ v 157 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b15 : v 15 := u6x0 (d3662 v h) (neg2 b100) (neg2 b32) (neg2 b31) (neg2 b178) (neg2 b86)
  have b18 : v 18 := u5x0 (d3667 v h) (neg2 b100) b157 b194 (neg2 b86)
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b80 : ¬ v 80 := u8x1 (d3665 v h) (neg2 b18) (neg2 b100) (neg2 b32) (neg2 b31) b157 (neg2 b178) (neg2 b86)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  exact u3x3 (d3070 v h) (neg2 b105) b109 b108

theorem d3669 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 99 ∨ ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  exact u4x4 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b38) (neg2 b39)

theorem d3670 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 80 ∨ v 211 ∨ ¬ v 99 ∨ ¬ v 31 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b6 : ¬ v 6 := u7x0 (d3602 v h) (neg2 b31) (neg2 b3) (neg2 b90) (neg2 b24) (neg2 b78) (neg2 b86)
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b165 : v 165 := u2x1 h.g10.c1435 (neg2 b213)
  have b30 : v 30 := u11x5 (d3277 v h) b80 b192 (neg2 b105) (neg2 b31) (neg2 b99) (neg2 b29) (neg2 b86) (neg2 b95) (neg2 b51) b6
  have b74 : ¬ v 74 := u5x0 (d3175 v h) (neg2 b29) (neg2 b30) (neg2 b90) (neg2 b60)
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b88 : v 88 := u2x1 h.g7.c1059 (neg2 b169)
  have b43 : v 43 := u3x2 h.g5.c681 (neg2 b109) (neg2 b88)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b31) (neg2 b43)
  exact u3x3 h.g13.c1842 (neg2 b255) (neg2 b54) b45

theorem d3671 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 31 ∨ v 157 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b100 : ¬ v 100 := u6x0 (d3668 v h) (neg2 b32) (neg2 b31) b157 (neg2 b178) (neg2 b86)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b80 : ¬ v 80 := u5x0 (d3669 v h) (neg2 b99) (neg2 b32) (neg2 b31) (neg2 b95)
  have b15 : v 15 := u7x0 (d3670 v h) b80 b211 (neg2 b99) (neg2 b31) (neg2 b178) (neg2 b86)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  exact u3x3 h.g5.c680 (neg2 b109) (neg2 b86) b29

theorem d3672 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 40 ∨ v 212 ∨ v 199 ∨ ¬ v 99 ∨ ¬ v 31 ∨ ¬ v 51 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b17 : ¬ v 17 := u4x1 (d3607 v h) (neg2 b80) (neg2 b99) (neg2 b95)
  have b26 : ¬ v 26 := u5x4 (d2251 v h) (neg2 b95) (neg2 b40) (neg2 b80) (neg2 b78)
  have b33 : ¬ v 33 := u4x1 h.g3.c391 (neg2 b31) (neg2 b38) (neg2 b40)
  have b19 : ¬ v 19 := u4x1 h.g2.c289 (neg2 b18) (neg2 b39) (neg2 b40)
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b128 : ¬ v 128 := u3x0 h.g5.c796 (neg2 b78) b26
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b160 : ¬ v 160 := u3x1 h.g10.c1440 (neg2 b213) b19
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d3673 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 195 ∨ ¬ v 24 ∨ ¬ v 191 := by
  apply Classical.byContradiction
  intro rejected
  have b211 : v 211 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b191 : v 191 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b57 : v 57 := u2x1 h.g10.c1420 (neg2 b211)
  have b17 : v 17 := u3x2 h.g10.c1424 (neg2 b211) (neg2 b54)
  have b20 : v 20 := u3x2 h.g8.c1217 (neg2 b191) (neg2 b57)
  have b27 : v 27 := u3x2 h.g9.c1262 (neg2 b195) (neg2 b57)
  exact u4x4 h.g2.c245 (neg2 b17) (neg2 b20) (neg2 b24) (neg2 b27)

theorem d3674 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 211 ∨ v 199 ∨ ¬ v 104 ∨ ¬ v 99 ∨ ¬ v 31 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b80 : v 80 := u7x1 (d3670 v h) b15 b211 (neg2 b99) (neg2 b31) (neg2 b178) (neg2 b86)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b40 : ¬ v 40 := u8x1 (d3672 v h) (neg2 b80) b212 b199 (neg2 b99) (neg2 b31) (neg2 b51) (neg2 b86)
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  exact u3x3 h.g4.c640 (neg2 b104) (neg2 b87) b40

theorem d3675 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 25 ∨ ¬ v 38 ∨ v 199 ∨ v 247 ∨ ¬ v 104 ∨ v 197 ∨ ¬ v 78 ∨ ¬ v 31 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b33 : v 33 := u3x2 h.g12.c1783 (neg2 b249) (neg2 b160)
  have b28 : ¬ v 28 := u4x1 h.g3.c330 (neg2 b24) (neg2 b31) (neg2 b35)
  have b40 : ¬ v 40 := u4x3 h.g3.c391 (neg2 b31) (neg2 b33) (neg2 b38)
  have b217 : ¬ v 217 := u3x0 h.g11.c1478 (neg2 b170) b28
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  exact u6x6 (d3079 v h) (neg2 b69) b197 (neg2 b78) b25 b87 b217

theorem d3676 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 199 ∨ v 247 ∨ ¬ v 104 ∨ v 197 ∨ ¬ v 55 ∨ ¬ v 99 ∨ ¬ v 31 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b214 : ¬ v 214 := u2x0 h.g10.c1444 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b25 : ¬ v 25 := u4x1 h.g3.c348 (neg2 b24) (neg2 b38) (neg2 b39)
  have b215 : ¬ v 215 := u3x0 h.g10.c1462 (neg2 b55) b25
  have b29 : v 29 := u11x0 (d3675 v h) b25 (neg2 b38) b199 b247 (neg2 b104) b197 (neg2 b78) (neg2 b31) (neg2 b178) (neg2 b86)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b108 : ¬ v 108 := u3x0 h.g5.c672 (neg2 b78) b22
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b217 : v 217 := u5x4 h.g10.c1442 (neg2 b78) b214 b215 b216
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b212 : v 212 := u8x2 (d3672 v h) (neg2 b80) (neg2 b40) b199 (neg2 b99) (neg2 b31) (neg2 b51) (neg2 b86)
  have b26 : ¬ v 26 := u5x4 (d2251 v h) (neg2 b95) (neg2 b40) (neg2 b80) (neg2 b78)
  have b19 : ¬ v 19 := u4x1 h.g2.c289 (neg2 b18) (neg2 b39) (neg2 b40)
  have b125 : ¬ v 125 := u3x1 h.g10.c1433 (neg2 b212) b19
  have b160 : ¬ v 160 := u3x1 h.g11.c1477 (neg2 b217) b26
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d3677 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 157 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b32 : ¬ v 32 := u5x0 (d3671 v h) (neg2 b31) b157 (neg2 b178) (neg2 b86)
  have b100 : ¬ v 100 := u3x0 (d2819 v h) b32 b102
  have b159 : ¬ v 159 := u3x0 h.g7.c1001 (neg2 b86) b32
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b123 : ¬ v 123 := u3x0 (d3599 v h) (neg2 b99) (neg2 b95)
  have b79 : ¬ v 79 := u3x1 h.g4.c592 (neg2 b99) b32
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b6 : ¬ v 6 := u7x0 (d3602 v h) (neg2 b31) (neg2 b3) (neg2 b90) (neg2 b24) (neg2 b78) (neg2 b86)
  have b195 : v 195 := u7x1 (d3605 v h) b32 b123 b157 b194 b158 (neg2 b86)
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b192 : ¬ v 192 := u4x2 h.g13.c2089 (neg2 b95) (neg2 b99) (neg2 b195)
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b247 : ¬ v 247 := u3x0 h.g12.c1768 (neg2 b55) b32
  have b199 : ¬ v 199 := u3x0 h.g9.c1306 (neg2 b55) b32
  have b211 : ¬ v 211 := u4x0 (d3673 v h) (neg2 b195) (neg2 b24) (neg2 b191)
  have b15 : v 15 := u8x0 (d3674 v h) b211 b199 (neg2 b104) (neg2 b99) (neg2 b31) (neg2 b178) (neg2 b86)
  have b80 : ¬ v 80 := u10x0 (d3676 v h) b199 b247 (neg2 b104) b197 (neg2 b55) (neg2 b99) (neg2 b31) (neg2 b178) (neg2 b86)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b29 : v 29 := u5x4 (d3214 v h) b80 b247 (neg2 b86) (neg2 b51)
  have b30 : v 30 := u11x5 (d3277 v h) b80 b192 (neg2 b105) (neg2 b31) (neg2 b99) (neg2 b29) (neg2 b86) (neg2 b95) (neg2 b51) b6
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b74 : ¬ v 74 := u5x0 (d3175 v h) (neg2 b29) (neg2 b30) (neg2 b90) (neg2 b60)
  have b16 : ¬ v 16 := u4x1 h.g2.c253 (neg2 b15) (neg2 b29) (neg2 b30)
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b189 : ¬ v 189 := u6x3 (d3006 v h) (neg2 b170) b172 (neg2 b15) (neg2 b3) (neg2 b77)
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b212 : ¬ v 212 := u3x0 h.g10.c1430 (neg2 b110) b16
  have b43 : ¬ v 43 := u4x2 h.g3.c401 (neg2 b29) (neg2 b31) (neg2 b45)
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b88 : ¬ v 88 := u3x1 h.g5.c681 (neg2 b109) b43
  have b165 : v 165 := u2x1 h.g10.c1435 (neg2 b213)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  exact u3x3 (d2470 v h) b169 (neg2 b165) b167

theorem d3678 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 18 ∨ ¬ v 100 ∨ ¬ v 104 ∨ v 199 ∨ ¬ v 3 ∨ ¬ v 90 ∨ v 198 ∨ ¬ v 105 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b33 : ¬ v 33 := u8x1 (d3590 v h) b108 (neg2 b105) b143 (neg2 b90) (neg2 b26) (neg2 b85) (neg2 b86)
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b10 : ¬ v 10 := u4x1 h.g1.c151 (neg2 b3) (neg2 b22) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g2.c289 (neg2 b18) (neg2 b39) (neg2 b40)
  have b162 : ¬ v 162 := u3x0 h.g7.c1015 (neg2 b69) b10
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d3679 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 32 ∨ ¬ v 104 ∨ v 247 ∨ v 199 ∨ v 157 ∨ ¬ v 3 ∨ ¬ v 51 ∨ ¬ v 105 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b18 : v 18 := u5x0 (d3667 v h) (neg2 b100) b157 b194 (neg2 b86)
  have b15 : v 15 := u10x0 (d3678 v h) (neg2 b18) (neg2 b100) (neg2 b104) b199 (neg2 b3) (neg2 b90) b198 (neg2 b105) (neg2 b86)
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b33 : v 33 := u3x2 h.g12.c1783 (neg2 b249) (neg2 b160)
  have b21 : ¬ v 21 := u4x1 h.g2.c270 (neg2 b18) (neg2 b32) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g2.c268 (neg2 b18) (neg2 b32) (neg2 b33)
  have b173 : ¬ v 173 := u3x0 h.g7.c1086 (neg2 b77) b21
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b162 : v 162 := u4x1 (d2469 v h) (neg2 b160) b163 b164
  have b13 : v 13 := u3x2 h.g7.c1077 (neg2 b172) (neg2 b51)
  have b9 : v 9 := u3x2 h.g7.c1014 (neg2 b162) (neg2 b51)
  exact u4x4 h.g0.c83 (neg2 b9) (neg2 b13) (neg2 b33) (neg2 b35)

theorem d3680 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 40 ∨ v 212 ∨ ¬ v 99 ∨ ¬ v 32 ∨ v 199 ∨ v 210 ∨ v 198 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b17 : ¬ v 17 := u4x1 (d3607 v h) (neg2 b80) (neg2 b99) (neg2 b95)
  have b26 : ¬ v 26 := u5x4 (d2251 v h) (neg2 b95) (neg2 b40) (neg2 b80) (neg2 b78)
  have b33 : ¬ v 33 := u4x1 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b19 : ¬ v 19 := u4x1 h.g2.c289 (neg2 b18) (neg2 b39) (neg2 b40)
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b128 : ¬ v 128 := u3x0 h.g5.c796 (neg2 b78) b26
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b160 : ¬ v 160 := u3x1 h.g10.c1440 (neg2 b213) b19
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d3682 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 170 ∨ ¬ v 29 ∨ ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 3 ∨ ¬ v 69 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b14 : ¬ v 14 := u4x1 h.g1.c174 (neg2 b3) (neg2 b29) (neg2 b35)
  have b21 : ¬ v 21 := u4x1 h.g2.c270 (neg2 b18) (neg2 b32) (neg2 b35)
  have b172 : ¬ v 172 := u3x0 h.g7.c1078 (neg2 b69) b14
  have b173 : ¬ v 173 := u3x0 h.g7.c1086 (neg2 b77) b21
  exact u3x3 (d2471 v h) (neg2 b170) b173 b172

theorem d3683 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 99 ∨ ¬ v 32 ∨ v 31 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b79 : ¬ v 79 := u3x1 h.g4.c552 (neg2 b95) b31
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b152 : ¬ v 152 := u2x0 h.g6.c951 (neg2 b54)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b80 : ¬ v 80 := u9x0 (d3680 v h) (neg2 b40) b212 (neg2 b99) (neg2 b32) b199 b210 b198 (neg2 b86)
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b35 : ¬ v 35 := u8x0 (d3682 v h) (neg2 b170) (neg2 b29) (neg2 b18) (neg2 b32) (neg2 b3) (neg2 b69) (neg2 b77)
  have b201 : ¬ v 201 := u3x0 h.g9.c1322 (neg2 b170) b35
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b9 : v 9 := u3x2 h.g8.c1133 (neg2 b178) (neg2 b125)
  have b129 : v 129 := u3x1 (d3074 v h) (neg2 b125) b128
  have b33 : v 33 := u3x2 h.g6.c804 (neg2 b129) (neg2 b86)
  have b19 : ¬ v 19 := u4x1 h.g2.c268 (neg2 b18) (neg2 b32) (neg2 b33)
  have b30 : ¬ v 30 := u4x2 h.g0.c72 (neg2 b2) (neg2 b9) (neg2 b33)
  have b16 : ¬ v 16 := u17x4 (d3266 v h) (neg2 b99) b30 (neg2 b90) b31 (neg2 b95) b152 b246 b210 b198 b190 b186 b177 b176 b19 (neg2 b86) b15
  have b148 : v 148 := u6x1 (d3280 v h) b30 b113 (neg2 b86) (neg2 b90) b186
  exact u3x3 h.g6.c930 (neg2 b148) (neg2 b77) b16

theorem d3684 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 157 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b31 : ¬ v 31 := u4x0 (d3677 v h) b157 (neg2 b178) (neg2 b86)
  have b79 : ¬ v 79 := u3x1 h.g4.c552 (neg2 b95) b31
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b152 : ¬ v 152 := u2x0 h.g6.c951 (neg2 b54)
  have b100 : ¬ v 100 := u10x0 (d3679 v h) (neg2 b32) (neg2 b104) b247 b199 b157 (neg2 b3) (neg2 b51) (neg2 b105) (neg2 b86)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b15 : v 15 := u6x0 (d3683 v h) (neg2 b99) (neg2 b32) b31 (neg2 b178) (neg2 b86)
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b80 : v 80 := u5x0 (d3214 v h) b247 (neg2 b86) (neg2 b51) b29
  have b22 : v 22 := u5x0 (d2651 v h) b29 (neg2 b90) (neg2 b86) (neg2 b78)
  have b16 : v 16 := u11x3 (d3281 v h) (neg2 b78) b31 b29 (neg2 b15) (neg2 b104) b152 (neg2 b90) (neg2 b95) (neg2 b51) (neg2 b2)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b37 : ¬ v 37 := u4x2 h.g2.c281 (neg2 b16) (neg2 b18) (neg2 b39)
  have b23 : ¬ v 23 := u4x3 h.g2.c232 (neg2 b15) (neg2 b16) (neg2 b22)
  have b148 : ¬ v 148 := u3x0 h.g6.c933 (neg2 b80) b37
  have b113 : ¬ v 113 := u3x0 h.g5.c703 (neg2 b78) b23
  exact u6x6 (d3280 v h) b30 b148 b113 (neg2 b86) (neg2 b90) b186

theorem d3685 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 213 ∨ v 15 ∨ ¬ v 99 ∨ v 31 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b79 : ¬ v 79 := u3x1 h.g4.c552 (neg2 b95) b31
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b152 : ¬ v 152 := u2x0 h.g6.c951 (neg2 b54)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b26 : ¬ v 26 := u5x4 (d2251 v h) (neg2 b95) (neg2 b40) (neg2 b80) (neg2 b78)
  have b19 : ¬ v 19 := u4x1 h.g2.c289 (neg2 b18) (neg2 b39) (neg2 b40)
  have b128 : ¬ v 128 := u3x0 h.g5.c796 (neg2 b78) b26
  have b160 : ¬ v 160 := u3x1 h.g10.c1440 (neg2 b213) b19
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b9 : v 9 := u3x2 h.g8.c1133 (neg2 b178) (neg2 b125)
  have b129 : v 129 := u3x1 (d3074 v h) (neg2 b125) b128
  have b37 : ¬ v 37 := u4x2 h.g0.c93 (neg2 b2) (neg2 b9) (neg2 b40)
  have b33 : v 33 := u3x2 h.g6.c804 (neg2 b129) (neg2 b86)
  have b148 : ¬ v 148 := u3x0 h.g6.c933 (neg2 b80) b37
  have b30 : ¬ v 30 := u4x2 h.g0.c72 (neg2 b2) (neg2 b9) (neg2 b33)
  have b113 : v 113 := u6x2 (d3280 v h) b30 b148 (neg2 b86) (neg2 b90) b186
  have b16 : ¬ v 16 := u17x4 (d3266 v h) (neg2 b99) b30 (neg2 b90) b31 (neg2 b95) b152 b246 b210 b198 b190 b186 b177 b176 b19 (neg2 b86) b15
  exact u3x3 h.g5.c702 (neg2 b113) (neg2 b77) b16

theorem d3686 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 211 ∨ ¬ v 99 ∨ v 31 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inl z))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b165 : v 165 := u2x1 h.g10.c1435 (neg2 b213)
  have b80 : ¬ v 80 := u7x0 (d3685 v h) (neg2 b213) b15 (neg2 b99) b31 (neg2 b178) (neg2 b86)
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b34 : v 34 := u3x2 h.g12.c1784 (neg2 b249) (neg2 b165)
  have b12 : ¬ v 12 := u4x1 h.g1.c173 (neg2 b3) (neg2 b29) (neg2 b34)
  have b167 : ¬ v 167 := u3x0 h.g7.c1046 (neg2 b69) b12
  have b189 : ¬ v 189 := u3x0 h.g8.c1186 (neg2 b165) b12
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b88 : v 88 := u2x1 h.g7.c1059 (neg2 b169)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b43 : v 43 := u3x2 h.g5.c681 (neg2 b109) (neg2 b88)
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  have b30 : v 30 := u3x2 h.g5.c711 (neg2 b114) (neg2 b86)
  have b44 : v 44 := u3x2 h.g5.c712 (neg2 b114) (neg2 b88)
  exact u4x4 h.g3.c400 (neg2 b29) (neg2 b30) (neg2 b43) (neg2 b44)

theorem d3687 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 160 ∨ ¬ v 29 ∨ ¬ v 22 ∨ ¬ v 39 ∨ ¬ v 80 ∨ ¬ v 195 ∨ ¬ v 18 ∨ v 222 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b165 : v 165 := u2x1 h.g10.c1435 (neg2 b213)
  have b19 : v 19 := u3x2 h.g10.c1440 (neg2 b213) (neg2 b160)
  have b57 : ¬ v 57 := u6x0 (d2699 v h) (neg2 b165) (neg2 b195) (neg2 b86) (neg2 b22) (neg2 b29)
  have b40 : ¬ v 40 := u4x3 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b39)
  have b223 : ¬ v 223 := u2x0 h.g11.c1531 b57
  have b225 : ¬ v 225 := u3x0 h.g11.c1552 (neg2 b160) b40
  exact u4x4 (d2472 v h) b223 b225 (neg2 b80) b222

theorem d3688 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 29 ∨ ¬ v 22 ∨ ¬ v 39 ∨ ¬ v 80 ∨ v 211 ∨ ¬ v 195 ∨ ¬ v 18 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b213 : ¬ v 213 := u10x0 (d3687 v h) (neg2 b160) (neg2 b29) (neg2 b22) (neg2 b39) (neg2 b80) (neg2 b195) (neg2 b18) b222 (neg2 b86)
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b130 : v 130 := u2x1 h.g10.c1428 (neg2 b212)
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b11 : v 11 := u3x2 h.g8.c1134 (neg2 b178) (neg2 b130)
  have b34 : v 34 := u3x2 h.g6.c836 (neg2 b134) (neg2 b86)
  have b30 : ¬ v 30 := u4x2 h.g0.c73 (neg2 b2) (neg2 b11) (neg2 b34)
  have b12 : ¬ v 12 := u4x1 h.g1.c173 (neg2 b3) (neg2 b29) (neg2 b34)
  have b145 : ¬ v 145 := u3x1 h.g9.c1318 (neg2 b201) b30
  have b188 : ¬ v 188 := u3x0 h.g8.c1179 (neg2 b130) b12
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d3689 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 9 ∨ ¬ v 39 ∨ v 211 ∨ ¬ v 18 ∨ ¬ v 104 ∨ ¬ v 2 ∨ ¬ v 51 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b40 : ¬ v 40 := u4x3 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b39)
  have b16 : ¬ v 16 := u4x2 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b19)
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  exact u5x5 (d3213 v h) b87 b211 (neg2 b77) (neg2 b51) b16

theorem d3690 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 22 ∨ ¬ v 39 ∨ ¬ v 80 ∨ v 211 ∨ ¬ v 195 ∨ ¬ v 18 ∨ ¬ v 104 ∨ v 199 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b201 : ¬ v 201 := u10x0 (d3688 v h) (neg2 b29) (neg2 b22) (neg2 b39) (neg2 b80) b211 (neg2 b195) (neg2 b18) (neg2 b178) (neg2 b86)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b9 : v 9 := u3x2 h.g8.c1133 (neg2 b178) (neg2 b125)
  have b19 : ¬ v 19 := u9x0 (d3689 v h) (neg2 b9) (neg2 b39) b211 (neg2 b18) (neg2 b104) (neg2 b2) (neg2 b51) (neg2 b77)
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b129 : v 129 := u3x1 (d3074 v h) (neg2 b125) b128
  have b87 : v 87 := u2x1 h.g6.c799 (neg2 b129)
  have b33 : v 33 := u3x2 h.g6.c804 (neg2 b129) (neg2 b86)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b10 : ¬ v 10 := u4x1 h.g1.c172 (neg2 b3) (neg2 b29) (neg2 b33)
  have b30 : ¬ v 30 := u4x2 h.g0.c72 (neg2 b2) (neg2 b9) (neg2 b33)
  have b37 : ¬ v 37 := u4x2 h.g0.c93 (neg2 b2) (neg2 b9) (neg2 b40)
  have b188 : ¬ v 188 := u3x0 h.g8.c1178 (neg2 b125) b10
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b148 : ¬ v 148 := u3x0 h.g6.c933 (neg2 b80) b37
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  exact u2x2 h.g8.c1181 (neg2 b189) b145

theorem d3691 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 39 ∨ ¬ v 80 ∨ ¬ v 15 ∨ ¬ v 195 ∨ ¬ v 18 ∨ ¬ v 78 ∨ v 31 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b211 : ¬ v 211 := u4x0 (d3673 v h) (neg2 b195) (neg2 b24) (neg2 b191)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b79 : ¬ v 79 := u3x1 h.g4.c552 (neg2 b95) b31
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b152 : ¬ v 152 := u2x0 h.g6.c951 (neg2 b54)
  have b29 : ¬ v 29 := u11x0 (d3690 v h) (neg2 b22) (neg2 b39) (neg2 b80) b211 (neg2 b195) (neg2 b18) (neg2 b104) b199 (neg2 b178) (neg2 b86)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b16 : v 16 := u11x3 (d3281 v h) (neg2 b78) b31 b29 (neg2 b15) (neg2 b104) b152 (neg2 b90) (neg2 b95) (neg2 b51) (neg2 b2)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b37 : ¬ v 37 := u4x2 h.g2.c281 (neg2 b16) (neg2 b18) (neg2 b39)
  have b23 : ¬ v 23 := u4x3 h.g2.c232 (neg2 b15) (neg2 b16) (neg2 b22)
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b148 : ¬ v 148 := u3x0 h.g6.c933 (neg2 b80) b37
  have b113 : ¬ v 113 := u3x0 h.g5.c703 (neg2 b78) b23
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b30 : v 30 := u6x0 (d3280 v h) b148 b113 (neg2 b86) (neg2 b90) b186
  have b21 : ¬ v 21 := u4x1 h.g2.c263 (neg2 b16) (neg2 b30) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g0.c74 (neg2 b2) (neg2 b30) (neg2 b35)
  have b173 : ¬ v 173 := u3x0 h.g7.c1086 (neg2 b77) b21
  have b172 : ¬ v 172 := u3x0 h.g7.c1077 (neg2 b51) b13
  exact u3x3 (d2471 v h) (neg2 b170) b173 b172

theorem d3692 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 195 ∨ ¬ v 99 ∨ v 31 ∨ ¬ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b211 : ¬ v 211 := u4x0 (d3673 v h) (neg2 b195) (neg2 b24) (neg2 b191)
  have b15 : v 15 := u6x0 (d3686 v h) b211 (neg2 b99) b31 (neg2 b178) (neg2 b86)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b79 : ¬ v 79 := u3x1 h.g4.c552 (neg2 b95) b31
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b214 : ¬ v 214 := u2x0 h.g10.c1444 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b25 : ¬ v 25 := u4x1 h.g3.c348 (neg2 b24) (neg2 b38) (neg2 b39)
  have b215 : ¬ v 215 := u3x0 h.g10.c1462 (neg2 b55) b25
  have b22 : ¬ v 22 := u10x0 (d3691 v h) (neg2 b39) (neg2 b80) (neg2 b15) (neg2 b195) (neg2 b18) (neg2 b78) b31 (neg2 b178) (neg2 b86)
  have b29 : v 29 := u5x1 (d2651 v h) b22 (neg2 b90) (neg2 b86) (neg2 b78)
  have b108 : ¬ v 108 := u3x0 h.g5.c672 (neg2 b78) b22
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b217 : v 217 := u5x4 h.g10.c1442 (neg2 b78) b214 b215 b216
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b26 : ¬ v 26 := u5x4 (d2251 v h) (neg2 b95) (neg2 b40) (neg2 b80) (neg2 b78)
  have b128 : ¬ v 128 := u3x0 h.g5.c796 (neg2 b78) b26
  have b160 : ¬ v 160 := u3x1 h.g11.c1477 (neg2 b217) b26
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b9 : v 9 := u3x2 h.g8.c1133 (neg2 b178) (neg2 b125)
  have b129 : v 129 := u3x1 (d3074 v h) (neg2 b125) b128
  have b37 : ¬ v 37 := u4x2 h.g0.c93 (neg2 b2) (neg2 b9) (neg2 b40)
  have b33 : v 33 := u3x2 h.g6.c804 (neg2 b129) (neg2 b86)
  have b148 : ¬ v 148 := u3x0 h.g6.c933 (neg2 b80) b37
  have b149 : ¬ v 149 := u3x0 h.g6.c940 (neg2 b87) b37
  have b10 : ¬ v 10 := u4x1 h.g1.c172 (neg2 b3) (neg2 b29) (neg2 b33)
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b188 : ¬ v 188 := u3x0 h.g8.c1178 (neg2 b125) b10
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d3693 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 170 ∨ ¬ v 29 ∨ ¬ v 15 ∨ ¬ v 3 ∨ ¬ v 69 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b14 : ¬ v 14 := u4x1 h.g1.c174 (neg2 b3) (neg2 b29) (neg2 b35)
  have b21 : ¬ v 21 := u4x1 h.g2.c258 (neg2 b15) (neg2 b29) (neg2 b35)
  have b172 : ¬ v 172 := u3x0 h.g7.c1078 (neg2 b69) b14
  have b173 : ¬ v 173 := u3x0 h.g7.c1086 (neg2 b77) b21
  exact u3x3 (d2471 v h) (neg2 b170) b173 b172

theorem d3694 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 8 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b152 : ¬ v 152 := u2x0 h.g6.c951 (neg2 b54)
  have b61 : ¬ v 61 := u4x0 h.g13.c1909 (neg2 b95) (neg2 b178) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b157 : ¬ v 157 := u3x0 h.g7.c984 (neg2 b69) b8
  have b31 : ¬ v 31 := u4x0 (d3677 v h) b157 (neg2 b178) (neg2 b86)
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b32 : ¬ v 32 := u4x0 (d3684 v h) b157 (neg2 b178) (neg2 b86)
  have b100 : ¬ v 100 := u3x0 (d2819 v h) b32 b102
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b123 : ¬ v 123 := u3x0 (d3599 v h) (neg2 b99) (neg2 b95)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b195 : v 195 := u7x1 (d3605 v h) b32 b123 b157 b194 b158 (neg2 b86)
  have b211 : ¬ v 211 := u4x0 (d3673 v h) (neg2 b195) (neg2 b24) (neg2 b191)
  have b15 : v 15 := u6x0 (d3686 v h) b211 (neg2 b99) b31 (neg2 b178) (neg2 b86)
  have b80 : ¬ v 80 := u6x0 (d3692 v h) (neg2 b195) (neg2 b99) b31 (neg2 b178) (neg2 b86)
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b29 : v 29 := u5x4 (d3214 v h) b80 b247 (neg2 b86) (neg2 b51)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b35 : ¬ v 35 := u7x0 (d3693 v h) (neg2 b170) (neg2 b29) (neg2 b15) (neg2 b3) (neg2 b69) (neg2 b77)
  have b201 : ¬ v 201 := u3x0 h.g9.c1322 (neg2 b170) b35
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b9 : v 9 := u3x2 h.g8.c1133 (neg2 b178) (neg2 b125)
  have b129 : v 129 := u3x1 (d3074 v h) (neg2 b125) b128
  have b33 : v 33 := u3x2 h.g6.c804 (neg2 b129) (neg2 b86)
  have b30 : ¬ v 30 := u4x2 h.g0.c72 (neg2 b2) (neg2 b9) (neg2 b33)
  have b16 : ¬ v 16 := u14x7 (d3265 v h) b80 (neg2 b24) (neg2 b78) b30 b187 b147 b31 (neg2 b77) b152 b246 b190 b186 (neg2 b86)
  have b148 : v 148 := u6x1 (d3280 v h) b30 b113 (neg2 b86) (neg2 b90) b186
  exact u3x3 h.g6.c930 (neg2 b148) (neg2 b77) b16

theorem d3695 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 80 ∨ ¬ v 31 ∨ ¬ v 32 ∨ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b99 : ¬ v 99 := u5x1 (d3669 v h) (neg2 b80) (neg2 b32) (neg2 b31) (neg2 b95)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b39 : ¬ v 39 := u4x3 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b38)
  have b87 : ¬ v 87 := u3x1 h.g4.c600 (neg2 b100) b39
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b159 : ¬ v 159 := u2x0 (d3666 v h) (neg2 b100)
  have b158 : ¬ v 158 := u3x0 h.g7.c995 (neg2 b80) b39
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b226 : ¬ v 226 := u2x0 h.g11.c1556 (neg2 b51)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b61 : ¬ v 61 := u4x0 h.g13.c1910 (neg2 b95) (neg2 b179) (neg2 b191)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b157 : ¬ v 157 := u4x2 (d2409 v h) (neg2 b90) (neg2 b179) (neg2 b51)
  have b74 : ¬ v 74 := u9x0 (d3573 v h) (neg2 b140) b228 b226 b142 (neg2 b60) (neg2 b32) (neg2 b100) (neg2 b86)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b18 : v 18 := u5x0 (d3667 v h) (neg2 b100) b157 b194 (neg2 b86)
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b192 : ¬ v 192 := u10x3 (d3560 v h) (neg2 b80) b197 (neg2 b145) (neg2 b31) (neg2 b51) b222 b194 (neg2 b100) (neg2 b95)
  have b16 : v 16 := u9x8 (d3217 v h) (neg2 b145) b192 (neg2 b38) (neg2 b77) (neg2 b86) (neg2 b31) (neg2 b51) b17
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b165 : v 165 := u2x1 h.g10.c1435 (neg2 b213)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b88 : v 88 := u2x1 h.g7.c1059 (neg2 b169)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  exact u4x4 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b45) (neg2 b46)

theorem d3696 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 31 ∨ ¬ v 32 ∨ v 178 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b51 : ¬ v 51 := u6x0 (d3695 v h) (neg2 b80) (neg2 b31) (neg2 b32) b178 (neg2 b86)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b5 : ¬ v 5 := u5x2 (d3543 v h) (neg2 b80) (neg2 b2) (neg2 b91) (neg2 b95)
  exact u3x3 h.g4.c549 (neg2 b95) (neg2 b75) b5

theorem d3697 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 197 ∨ ¬ v 145 ∨ ¬ v 51 ∨ v 248 ∨ v 244 ∨ v 128 ∨ v 123 ∨ v 113 ∨ ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b24 : v 24 := u3x2 h.g9.c1260 (neg2 b195) (neg2 b54)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b23 : v 23 := u7x0 (d3098 v h) b25 b196 b244 (neg2 b85) b113 (neg2 b51)
  have b30 : v 30 := u7x0 (d3579 v h) b128 b33 (neg2 b145) b248 (neg2 b69) (neg2 b86)
  exact u4x4 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d3698 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 31 ∨ ¬ v 32 ∨ v 8 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b178 : ¬ v 178 := u3x0 (d3694 v h) b8 (neg2 b86)
  have b80 : ¬ v 80 := u5x0 (d3696 v h) (neg2 b31) (neg2 b32) b178 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b61 : ¬ v 61 := u4x0 h.g13.c1910 (neg2 b95) (neg2 b179) (neg2 b191)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b155 : ¬ v 155 := u3x1 h.g8.c1184 (neg2 b189) b8
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b100 : ¬ v 100 := u12x0 (d3697 v h) b197 (neg2 b145) (neg2 b51) b248 b244 b128 b123 b113 (neg2 b31) (neg2 b32) (neg2 b86)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b16 : ¬ v 16 := u8x1 (d3598 v h) (neg2 b32) (neg2 b145) (neg2 b31) b147 (neg2 b99) (neg2 b95) (neg2 b86)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b213 : ¬ v 213 := u3x0 h.g10.c1437 (neg2 b145) b16
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b88 : v 88 := u2x1 h.g6.c934 (neg2 b149)
  have b130 : v 130 := u2x1 h.g10.c1428 (neg2 b212)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b45 : v 45 := u3x2 h.g13.c1842 (neg2 b255) (neg2 b54)
  have b34 : v 34 := u3x2 h.g6.c836 (neg2 b134) (neg2 b86)
  have b48 : v 48 := u3x2 h.g6.c837 (neg2 b134) (neg2 b88)
  exact u4x4 h.g3.c413 (neg2 b31) (neg2 b34) (neg2 b45) (neg2 b48)

theorem d3699 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 32 ∨ v 8 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b178 : ¬ v 178 := u3x0 (d3694 v h) b8 (neg2 b86)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b80 : ¬ v 80 := u5x0 (d3696 v h) (neg2 b31) (neg2 b32) b178 (neg2 b86)
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b51 : ¬ v 51 := u5x0 (d3698 v h) (neg2 b31) (neg2 b32) b8 (neg2 b86)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b159 : ¬ v 159 := u2x0 (d3666 v h) (neg2 b100)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b186 : v 186 := u5x2 (d2363 v h) (neg2 b191) b187 (neg2 b95) (neg2 b91)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b173 : ¬ v 173 := u5x0 (d2996 v h) (neg2 b3) (neg2 b15) (neg2 b76) (neg2 b77)
  have b74 : ¬ v 74 := u2x1 h.g8.c1159 (neg2 b186)
  have b182 : ¬ v 182 := u3x1 h.g8.c1162 (neg2 b186) b8
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b24 : ¬ v 24 := u15x0 (d3551 v h) (neg2 b31) b128 b248 b244 b173 (neg2 b5) (neg2 b2) b113 b148 (neg2 b26) (neg2 b32) (neg2 b85) b8 (neg2 b86)
  have b157 : ¬ v 157 := u2x0 h.g7.c981 b74
  have b194 : ¬ v 194 := u2x0 h.g9.c1242 b182
  have b195 : ¬ v 195 := u3x0 h.g9.c1260 (neg2 b54) b24
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  exact u2x2 h.g9.c1271 (neg2 b197) b155

theorem d3700 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 26 ∨ ¬ v 18 ∨ ¬ v 38 ∨ ¬ v 145 ∨ ¬ v 51 ∨ ¬ v 104 ∨ v 247 ∨ v 199 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b24 : v 24 := u3x2 h.g9.c1260 (neg2 b195) (neg2 b54)
  have b211 : ¬ v 211 := u4x0 (d3673 v h) (neg2 b195) (neg2 b24) (neg2 b191)
  have b40 : ¬ v 40 := u4x3 h.g3.c349 (neg2 b24) (neg2 b26) (neg2 b38)
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b16 : v 16 := u5x4 (d3213 v h) b87 b211 (neg2 b77) (neg2 b51)
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b249 : ¬ v 249 := u3x0 h.g12.c1780 (neg2 b145) b30
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b33 : v 33 := u3x2 h.g12.c1776 (neg2 b248) (neg2 b125)
  have b128 : v 128 := u3x2 (d3074 v h) (neg2 b125) b129
  have b19 : ¬ v 19 := u4x1 h.g2.c268 (neg2 b18) (neg2 b32) (neg2 b33)
  exact u3x3 h.g5.c795 (neg2 b128) (neg2 b77) b19

theorem d3702 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 26 ∨ ¬ v 18 ∨ ¬ v 85 ∨ ¬ v 145 ∨ ¬ v 2 ∨ v 147 ∨ ¬ v 179 ∨ v 186 ∨ ¬ v 32 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b30 : v 30 := u3x2 h.g9.c1318 (neg2 b201) (neg2 b145)
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b16 : ¬ v 16 := u4x0 h.g2.c260 (neg2 b18) (neg2 b30) (neg2 b32)
  have b23 : ¬ v 23 := u4x2 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b26)
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  exact u7x7 (d3362 v h) b23 b187 (neg2 b85) b113 b148 b147 b186

theorem d3703 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 38 ∨ v 197 ∨ ¬ v 179 ∨ ¬ v 51 ∨ ¬ v 104 ∨ v 247 ∨ v 199 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b61 : ¬ v 61 := u4x0 h.g13.c1910 (neg2 b95) (neg2 b179) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b157 : ¬ v 157 := u4x2 (d2409 v h) (neg2 b90) (neg2 b179) (neg2 b51)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b18 : v 18 := u5x0 (d3667 v h) (neg2 b100) b157 b194 (neg2 b86)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b195 : ¬ v 195 := u11x0 (d3700 v h) (neg2 b26) (neg2 b18) (neg2 b38) (neg2 b145) (neg2 b51) (neg2 b104) b247 b199 (neg2 b32) (neg2 b86)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b201 : ¬ v 201 := u11x0 (d3702 v h) (neg2 b26) (neg2 b18) (neg2 b85) (neg2 b145) (neg2 b2) b147 (neg2 b179) b186 (neg2 b32) (neg2 b77)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b248 : ¬ v 248 := u4x0 (d2547 v h) (neg2 b196) (neg2 b200) (neg2 b26)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b29 : v 29 := u3x2 h.g12.c1779 (neg2 b249) (neg2 b140)
  have b30 : v 30 := u3x2 h.g12.c1780 (neg2 b249) (neg2 b145)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b16 : ¬ v 16 := u4x0 h.g2.c260 (neg2 b18) (neg2 b30) (neg2 b32)
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b19 : v 19 := u8x4 (d3286 v h) (neg2 b145) b201 (neg2 b100) b16 b147 (neg2 b77) (neg2 b51)
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b88 : ¬ v 88 := u5x0 (d2375 v h) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)
  exact u2x2 h.g6.c903 (neg2 b144) b88

theorem d3704 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 163 ∨ ¬ v 145 ∨ ¬ v 2 ∨ ¬ v 90 ∨ ¬ v 179 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b61 : ¬ v 61 := u4x0 h.g13.c1910 (neg2 b95) (neg2 b179) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b29 : v 29 := u3x2 h.g9.c1317 (neg2 b201) (neg2 b140)
  have b30 : v 30 := u3x2 h.g9.c1318 (neg2 b201) (neg2 b145)
  have b162 : v 162 := u7x6 (d2226 v h) (neg2 b160) (neg2 b30) (neg2 b179) (neg2 b2) b163 (neg2 b86)
  have b74 : ¬ v 74 := u5x0 (d3175 v h) (neg2 b29) (neg2 b30) (neg2 b90) (neg2 b60)
  exact u2x2 h.g7.c1012 (neg2 b162) b74

theorem d3705 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 39 ∨ ¬ v 104 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b129 : v 129 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : v 87 := u2x1 h.g6.c799 (neg2 b129)
  have b33 : v 33 := u3x2 h.g6.c804 (neg2 b129) (neg2 b86)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  exact u4x4 h.g3.c394 (neg2 b32) (neg2 b33) (neg2 b39) (neg2 b40)

theorem d3706 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 129 ∨ ¬ v 78 ∨ ¬ v 145 ∨ ¬ v 2 ∨ ¬ v 90 ∨ ¬ v 179 ∨ v 198 ∨ v 199 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b128 : ¬ v 128 := u3x0 h.g5.c796 (neg2 b78) b26
  have b163 : ¬ v 163 := u3x0 h.g7.c1024 (neg2 b78) b26
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b201 : ¬ v 201 := u7x0 (d3704 v h) b163 (neg2 b145) (neg2 b2) (neg2 b90) (neg2 b179) (neg2 b86)
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d3707 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 197 ∨ ¬ v 179 ∨ ¬ v 51 ∨ ¬ v 104 ∨ v 247 ∨ v 199 ∨ ¬ v 32 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b61 : ¬ v 61 := u4x0 h.g13.c1910 (neg2 b95) (neg2 b179) (neg2 b191)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b100 : ¬ v 100 := u10x0 (d3703 v h) (neg2 b38) b197 (neg2 b179) (neg2 b51) (neg2 b104) b247 b199 (neg2 b32) (neg2 b86)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b123 : ¬ v 123 := u3x0 (d3599 v h) (neg2 b99) (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b129 : ¬ v 129 := u5x0 (d3705 v h) (neg2 b39) (neg2 b104) (neg2 b32) (neg2 b86)
  have b26 : v 26 := u10x0 (d3706 v h) b129 (neg2 b78) (neg2 b145) (neg2 b2) (neg2 b90) (neg2 b179) b198 b199 (neg2 b86)
  have b195 : ¬ v 195 := u11x0 (d3700 v h) (neg2 b26) (neg2 b18) (neg2 b38) (neg2 b145) (neg2 b51) (neg2 b104) b247 b199 (neg2 b32) (neg2 b86)
  have b40 : ¬ v 40 := u5x1 (d2251 v h) (neg2 b95) (neg2 b80) (neg2 b78) (neg2 b26)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b124 : ¬ v 124 := u2x0 h.g5.c768 b87
  exact u3x3 (d3073 v h) (neg2 b120) b124 b123

theorem d3708 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 32 ∨ v 8 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b31 : ¬ v 31 := u4x0 (d3699 v h) (neg2 b32) b8 (neg2 b86)
  have b79 : ¬ v 79 := u3x1 h.g4.c552 (neg2 b95) b31
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b178 : ¬ v 178 := u3x0 (d3694 v h) b8 (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b61 : ¬ v 61 := u4x0 h.g13.c1910 (neg2 b95) (neg2 b179) (neg2 b191)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b155 : ¬ v 155 := u3x1 h.g8.c1184 (neg2 b189) b8
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b80 : ¬ v 80 := u9x0 (d3707 v h) b197 (neg2 b179) (neg2 b51) (neg2 b104) b247 b199 (neg2 b32) (neg2 b86)
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b29 : v 29 := u5x4 (d3214 v h) b80 b247 (neg2 b86) (neg2 b51)
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b201 : ¬ v 201 := u7x0 (d3058 v h) b192 b31 (neg2 b179) b248 (neg2 b86) (neg2 b51)
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b30 : v 30 := u3x2 h.g12.c1780 (neg2 b249) (neg2 b145)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b74 : ¬ v 74 := u5x0 (d3175 v h) (neg2 b29) (neg2 b30) (neg2 b90) (neg2 b60)
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b129 : v 129 := u3x1 (d3074 v h) (neg2 b125) b128
  have b15 : ¬ v 15 := u6x2 (d3006 v h) (neg2 b170) b172 (neg2 b189) (neg2 b3) (neg2 b77)
  have b87 : v 87 := u2x1 h.g6.c799 (neg2 b129)
  have b36 : ¬ v 36 := u4x3 (d3056 v h) (neg2 b129) (neg2 b29) (neg2 b104)
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b144 : ¬ v 144 := u3x0 h.g6.c909 (neg2 b87) b36
  exact u4x4 (d2465 v h) (neg2 b140) b143 b144 b142

theorem d3709 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 8 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b178 : ¬ v 178 := u3x0 (d3694 v h) b8 (neg2 b86)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b31 : ¬ v 31 := u4x0 (d3699 v h) (neg2 b32) b8 (neg2 b86)
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b51 : ¬ v 51 := u4x0 (d3708 v h) (neg2 b32) b8 (neg2 b86)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b179 : ¬ v 179 := u4x2 h.g13.c1910 (neg2 b61) (neg2 b95) (neg2 b191)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b186 : v 186 := u5x2 (d2363 v h) (neg2 b191) b187 (neg2 b95) (neg2 b91)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b173 : ¬ v 173 := u5x0 (d2996 v h) (neg2 b3) (neg2 b15) (neg2 b76) (neg2 b77)
  have b74 : ¬ v 74 := u2x1 h.g8.c1159 (neg2 b186)
  have b177 : ¬ v 177 := u4x2 h.g13.c1876 (neg2 b61) (neg2 b91) (neg2 b186)
  have b182 : ¬ v 182 := u3x1 h.g8.c1162 (neg2 b186) b8
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b157 : ¬ v 157 := u2x0 h.g7.c981 b74
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b176 : v 176 := u4x0 h.g7.c1106 b177 b178 b179
  have b194 : ¬ v 194 := u2x0 h.g9.c1242 b182
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b18 : v 18 := u5x0 (d3667 v h) (neg2 b100) b157 b194 (neg2 b86)
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b175 : v 175 := u2x1 h.g7.c1107 (neg2 b176)
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b246 : ¬ v 246 := u3x0 h.g12.c1757 (neg2 b175) b29
  exact u5x5 h.g12.c1748 (neg2 b86) b246 b247 b248 b249

theorem d3710 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 31 ∨ v 8 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : ¬ v 32 := u3x0 (d3709 v h) b8 (neg2 b86)
  have b100 : ¬ v 100 := u3x0 (d2819 v h) b32 b102
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b194 : ¬ v 194 := u4x3 h.g13.c2086 (neg2 b95) (neg2 b99) (neg2 b191)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b123 : ¬ v 123 := u3x0 (d3599 v h) (neg2 b99) (neg2 b95)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b178 : ¬ v 178 := u3x0 (d3694 v h) b8 (neg2 b86)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b76 : ¬ v 76 := u3x1 h.g4.c590 (neg2 b99) b8
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b157 : ¬ v 157 := u4x2 (d2409 v h) (neg2 b90) (neg2 b179) (neg2 b51)
  have b195 : v 195 := u7x1 (d3605 v h) b32 b123 b157 b194 b158 (neg2 b86)
  have b192 : ¬ v 192 := u4x2 h.g13.c2089 (neg2 b95) (neg2 b99) (neg2 b195)
  have b159 : ¬ v 159 := u3x0 h.g7.c1001 (neg2 b86) b32
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b17 : ¬ v 17 := u4x1 (d3607 v h) (neg2 b80) (neg2 b99) (neg2 b95)
  have b25 : ¬ v 25 := u4x1 h.g3.c348 (neg2 b24) (neg2 b38) (neg2 b39)
  have b16 : v 16 := u9x8 (d3217 v h) (neg2 b145) b192 (neg2 b38) (neg2 b77) (neg2 b86) (neg2 b31) (neg2 b51) b17
  have b37 : ¬ v 37 := u4x2 h.g2.c281 (neg2 b16) (neg2 b18) (neg2 b39)
  have b148 : ¬ v 148 := u3x0 h.g6.c933 (neg2 b80) b37
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b87 : ¬ v 87 := u3x1 h.g6.c940 (neg2 b149) b37
  have b23 : ¬ v 23 := u4x0 h.g2.c322 (neg2 b24) (neg2 b30) (neg2 b31)
  have b217 : v 217 := u6x5 (d3079 v h) (neg2 b69) b197 (neg2 b78) b25 b87
  exact u3x3 h.g10.c1474 (neg2 b217) (neg2 b145) b23

theorem d3711 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 8 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b32 : ¬ v 32 := u3x0 (d3709 v h) b8 (neg2 b86)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b100 : ¬ v 100 := u3x0 (d2819 v h) b32 b102
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b194 : ¬ v 194 := u4x3 h.g13.c2086 (neg2 b95) (neg2 b99) (neg2 b191)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b123 : ¬ v 123 := u3x0 (d3599 v h) (neg2 b99) (neg2 b95)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b178 : ¬ v 178 := u3x0 (d3694 v h) b8 (neg2 b86)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b76 : ¬ v 76 := u3x1 h.g4.c590 (neg2 b99) b8
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b157 : ¬ v 157 := u4x2 (d2409 v h) (neg2 b90) (neg2 b179) (neg2 b51)
  have b195 : v 195 := u7x1 (d3605 v h) b32 b123 b157 b194 b158 (neg2 b86)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b199 : ¬ v 199 := u3x0 h.g9.c1306 (neg2 b55) b32
  have b247 : ¬ v 247 := u3x0 h.g12.c1768 (neg2 b55) b32
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b79 : ¬ v 79 := u3x1 h.g4.c592 (neg2 b99) b32
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b80 : ¬ v 80 := u4x0 (d3710 v h) (neg2 b31) b8 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b29 : v 29 := u5x4 (d3214 v h) b80 b247 (neg2 b86) (neg2 b51)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b143 : ¬ v 143 := u3x0 h.g6.c900 (neg2 b78) b22
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b26 : ¬ v 26 := u8x4 (d2355 v h) (neg2 b88) (neg2 b170) b256 (neg2 b95) (neg2 b24) (neg2 b104) b254
  have b45 : v 45 := u3x2 h.g13.c1842 (neg2 b255) (neg2 b54)
  have b129 : v 129 := u10x1 (d3706 v h) b26 (neg2 b78) (neg2 b145) (neg2 b2) (neg2 b90) (neg2 b179) b198 b199 (neg2 b86)
  have b33 : ¬ v 33 := u4x1 h.g3.c412 (neg2 b31) (neg2 b45) (neg2 b47)
  exact u3x3 h.g6.c804 (neg2 b129) (neg2 b86) b33

theorem d3712 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 39 ∨ v 8 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b32 : ¬ v 32 := u3x0 (d3709 v h) b8 (neg2 b86)
  have b100 : ¬ v 100 := u3x0 (d2819 v h) b32 b102
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b194 : ¬ v 194 := u4x3 h.g13.c2086 (neg2 b95) (neg2 b99) (neg2 b191)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b123 : ¬ v 123 := u3x0 (d3599 v h) (neg2 b99) (neg2 b95)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b178 : ¬ v 178 := u3x0 (d3694 v h) b8 (neg2 b86)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b76 : ¬ v 76 := u3x1 h.g4.c590 (neg2 b99) b8
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b157 : ¬ v 157 := u4x2 (d2409 v h) (neg2 b90) (neg2 b179) (neg2 b51)
  have b195 : v 195 := u7x1 (d3605 v h) b32 b123 b157 b194 b158 (neg2 b86)
  have b211 : ¬ v 211 := u4x0 (d3673 v h) (neg2 b195) (neg2 b24) (neg2 b191)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b79 : ¬ v 79 := u3x1 h.g4.c592 (neg2 b99) b32
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b163 : v 163 := u7x1 (d3704 v h) (neg2 b201) (neg2 b145) (neg2 b2) (neg2 b90) (neg2 b179) (neg2 b86)
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b19 : v 19 := u3x2 h.g7.c1023 (neg2 b163) (neg2 b77)
  exact u9x9 (d3689 v h) (neg2 b19) (neg2 b9) (neg2 b39) b211 (neg2 b18) (neg2 b104) (neg2 b2) (neg2 b51) (neg2 b77)

theorem d3713 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 125 ∨ v 25 ∨ ¬ v 80 ∨ v 211 ∨ v 197 ∨ ¬ v 145 ∨ ¬ v 69 ∨ ¬ v 104 ∨ ¬ v 78 ∨ ¬ v 51 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b40 : ¬ v 40 := u5x1 (d2251 v h) (neg2 b95) (neg2 b80) (neg2 b78) (neg2 b26)
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b16 : v 16 := u5x4 (d3213 v h) b87 b211 (neg2 b77) (neg2 b51)
  have b217 : v 217 := u6x5 (d3079 v h) (neg2 b69) b197 (neg2 b78) b25 b87
  have b128 : v 128 := u3x2 (d3074 v h) (neg2 b125) b129
  have b23 : v 23 := u3x2 h.g10.c1474 (neg2 b217) (neg2 b145)
  have b19 : v 19 := u3x2 h.g5.c795 (neg2 b128) (neg2 b77)
  exact u4x4 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b23) (neg2 b26)

theorem d3714 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 87 ∨ ¬ v 80 ∨ ¬ v 140 ∨ v 142 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b143 : ¬ v 143 := u3x0 h.g6.c902 (neg2 b80) b36
  have b144 : ¬ v 144 := u3x0 h.g6.c909 (neg2 b87) b36
  exact u4x4 (d2465 v h) (neg2 b140) b143 b144 b142

theorem d3715 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 8 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b32 : ¬ v 32 := u3x0 (d3709 v h) b8 (neg2 b86)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b100 : ¬ v 100 := u3x0 (d2819 v h) b32 b102
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b194 : ¬ v 194 := u4x3 h.g13.c2086 (neg2 b95) (neg2 b99) (neg2 b191)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b123 : ¬ v 123 := u3x0 (d3599 v h) (neg2 b99) (neg2 b95)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b178 : ¬ v 178 := u3x0 (d3694 v h) b8 (neg2 b86)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b76 : ¬ v 76 := u3x1 h.g4.c590 (neg2 b99) b8
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b157 : ¬ v 157 := u4x2 (d2409 v h) (neg2 b90) (neg2 b179) (neg2 b51)
  have b195 : v 195 := u7x1 (d3605 v h) b32 b123 b157 b194 b158 (neg2 b86)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b199 : ¬ v 199 := u3x0 h.g9.c1306 (neg2 b55) b32
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b211 : ¬ v 211 := u4x0 (d3673 v h) (neg2 b195) (neg2 b24) (neg2 b191)
  have b159 : ¬ v 159 := u3x0 h.g7.c1001 (neg2 b86) b32
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b79 : ¬ v 79 := u3x1 h.g4.c592 (neg2 b99) b32
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b214 : ¬ v 214 := u2x0 h.g10.c1444 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b25 : ¬ v 25 := u4x1 h.g3.c348 (neg2 b24) (neg2 b38) (neg2 b39)
  have b215 : ¬ v 215 := u3x0 h.g10.c1462 (neg2 b55) b25
  have b201 : ¬ v 201 := u4x0 (d3712 v h) (neg2 b39) b8 (neg2 b86)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b26 : ¬ v 26 := u12x0 (d3713 v h) (neg2 b125) b25 (neg2 b80) b211 b197 (neg2 b145) (neg2 b69) (neg2 b104) (neg2 b78) (neg2 b51) (neg2 b95)
  have b129 : v 129 := u10x1 (d3706 v h) b26 (neg2 b78) (neg2 b145) (neg2 b2) (neg2 b90) (neg2 b179) b198 b199 (neg2 b86)
  have b216 : ¬ v 216 := u3x0 h.g10.c1470 (neg2 b125) b26
  have b87 : v 87 := u2x1 h.g6.c799 (neg2 b129)
  have b217 : v 217 := u5x4 h.g10.c1442 (neg2 b78) b214 b215 b216
  have b22 : v 22 := u3x2 h.g10.c1473 (neg2 b217) (neg2 b140)
  have b36 : v 36 := u5x0 (d3714 v h) (neg2 b87) (neg2 b80) (neg2 b140) b142
  exact u4x4 h.g3.c338 (neg2 b22) (neg2 b24) (neg2 b36) (neg2 b38)

theorem d3716 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b178 : ¬ v 178 := u3x0 (d3694 v h) b8 (neg2 b86)
  have b32 : ¬ v 32 := u3x0 (d3709 v h) b8 (neg2 b86)
  have b100 : ¬ v 100 := u3x0 (d2819 v h) b32 b102
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b76 : ¬ v 76 := u3x1 h.g4.c590 (neg2 b99) b8
  have b194 : ¬ v 194 := u4x3 h.g13.c2086 (neg2 b95) (neg2 b99) (neg2 b191)
  have b123 : ¬ v 123 := u3x0 (d3599 v h) (neg2 b99) (neg2 b95)
  have b79 : ¬ v 79 := u3x1 h.g4.c592 (neg2 b99) b32
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b157 : ¬ v 157 := u4x2 (d2409 v h) (neg2 b90) (neg2 b179) (neg2 b51)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b195 : v 195 := u7x1 (d3605 v h) b32 b123 b157 b194 b158 (neg2 b86)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b192 : ¬ v 192 := u4x2 h.g13.c2089 (neg2 b95) (neg2 b99) (neg2 b195)
  have b247 : ¬ v 247 := u3x0 h.g12.c1768 (neg2 b55) b32
  have b199 : ¬ v 199 := u3x0 h.g9.c1306 (neg2 b55) b32
  have b31 : ¬ v 31 := u3x0 (d3711 v h) b8 (neg2 b86)
  have b80 : ¬ v 80 := u3x0 (d3715 v h) b8 (neg2 b86)
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b29 : v 29 := u5x4 (d3214 v h) b80 b247 (neg2 b86) (neg2 b51)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b201 : ¬ v 201 := u7x0 (d3058 v h) b192 b31 (neg2 b179) b248 (neg2 b86) (neg2 b51)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b30 : v 30 := u3x2 h.g12.c1780 (neg2 b249) (neg2 b145)
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b74 : ¬ v 74 := u5x0 (d3175 v h) (neg2 b29) (neg2 b30) (neg2 b90) (neg2 b60)
  have b129 : v 129 := u3x1 (d3074 v h) (neg2 b125) b128
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b87 : v 87 := u2x1 h.g6.c799 (neg2 b129)
  have b36 : ¬ v 36 := u4x3 (d3056 v h) (neg2 b129) (neg2 b29) (neg2 b104)
  have b15 : ¬ v 15 := u6x2 (d3006 v h) (neg2 b170) b172 (neg2 b189) (neg2 b3) (neg2 b77)
  have b144 : ¬ v 144 := u3x0 h.g6.c909 (neg2 b87) b36
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  exact u4x4 (d2465 v h) (neg2 b140) b143 b144 b142

theorem d3717 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 80 ∨ ¬ v 51 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b104 : v 104 := u3x0 (d3036 v h) (neg2 b80) (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b178 : v 178 := u5x3 (d3696 v h) (neg2 b80) (neg2 b31) (neg2 b32) (neg2 b86)
  have b99 : ¬ v 99 := u5x1 (d3669 v h) (neg2 b80) (neg2 b32) (neg2 b31) (neg2 b95)
  have b157 : v 157 := u4x1 (d3684 v h) (neg2 b32) (neg2 b178) (neg2 b86)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b74 : v 74 := u2x1 h.g7.c981 (neg2 b157)
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b15 : v 15 := u6x0 (d3662 v h) (neg2 b100) (neg2 b32) (neg2 b31) (neg2 b178) (neg2 b86)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b44 : v 44 := u3x2 h.g4.c507 (neg2 b90) (neg2 b74)
  have b148 : ¬ v 148 := u5x1 (d2324 v h) (neg2 b77) (neg2 b74) (neg2 b104) (neg2 b90)
  have b30 : ¬ v 30 := u4x2 h.g0.c71 (neg2 b2) (neg2 b7) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c295 (neg2 b15) (neg2 b43) (neg2 b44)
  have b113 : v 113 := u6x2 (d3280 v h) b30 b148 (neg2 b86) (neg2 b90) b186
  exact u3x3 h.g5.c702 (neg2 b113) (neg2 b77) b16

theorem d3718 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 32 ∨ ¬ v 104 ∨ ¬ v 51 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b8 : v 8 := u2x0 (d3716 v h) (neg2 b86)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b157 : v 157 := u4x1 (d3684 v h) (neg2 b32) (neg2 b178) (neg2 b86)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b74 : v 74 := u2x1 h.g7.c981 (neg2 b157)
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b15 : v 15 := u3x2 h.g5.c671 (neg2 b108) (neg2 b77)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b44 : v 44 := u3x2 h.g4.c507 (neg2 b90) (neg2 b74)
  have b148 : ¬ v 148 := u5x1 (d2324 v h) (neg2 b77) (neg2 b74) (neg2 b104) (neg2 b90)
  have b30 : ¬ v 30 := u4x2 h.g0.c71 (neg2 b2) (neg2 b7) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c295 (neg2 b15) (neg2 b43) (neg2 b44)
  have b113 : v 113 := u6x2 (d3280 v h) b30 b148 (neg2 b86) (neg2 b90) b186
  exact u3x3 h.g5.c702 (neg2 b113) (neg2 b77) b16

theorem d3719 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 80 ∨ ¬ v 51 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b104 : v 104 := u3x0 (d3036 v h) (neg2 b80) (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b8 : v 8 := u2x0 (d3716 v h) (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b31 : ¬ v 31 := u5x0 (d3717 v h) (neg2 b32) (neg2 b80) (neg2 b51) (neg2 b86)
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b178 : ¬ v 178 := u5x0 (d3718 v h) (neg2 b32) (neg2 b104) (neg2 b51) (neg2 b86)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b197 : v 197 := u9x1 (d3707 v h) (neg2 b80) (neg2 b179) (neg2 b51) (neg2 b104) b247 b199 (neg2 b32) (neg2 b86)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b15 : v 15 := u3x2 h.g6.c899 (neg2 b143) (neg2 b77)
  have b100 : ¬ v 100 := u4x0 h.g14.c2160 (neg2 b104) (neg2 b197) (neg2 b200)
  have b18 : ¬ v 18 := u4x3 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b15)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  exact u3x3 h.g4.c591 (neg2 b99) (neg2 b77) b18

theorem d3720 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 211 ∨ v 15 ∨ ¬ v 39 ∨ ¬ v 99 ∨ ¬ v 104 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b31 : v 31 := u6x3 (d3686 v h) b15 b211 (neg2 b99) (neg2 b178) (neg2 b86)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b199 : v 199 := u8x2 (d3674 v h) b15 b211 (neg2 b104) (neg2 b99) (neg2 b31) (neg2 b178) (neg2 b86)
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b19 : v 19 := u3x2 h.g8.c1216 (neg2 b191) (neg2 b56)
  exact u4x4 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b39) (neg2 b40)

theorem d3721 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 51 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b8 : v 8 := u2x0 (d3716 v h) (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b104 : v 104 := u3x0 (d3036 v h) (neg2 b80) (neg2 b95)
  have b32 : ¬ v 32 := u4x0 (d3719 v h) (neg2 b80) (neg2 b51) (neg2 b86)
  have b100 : ¬ v 100 := u3x0 (d2819 v h) b32 b102
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b17 : ¬ v 17 := u4x1 (d3607 v h) (neg2 b80) (neg2 b99) (neg2 b95)
  have b15 : ¬ v 15 := u4x2 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b18)
  have b36 : ¬ v 36 := u4x2 h.g1.c192 (neg2 b3) (neg2 b8) (neg2 b39)
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b178 : ¬ v 178 := u7x0 (d3720 v h) b211 b15 (neg2 b39) (neg2 b99) (neg2 b104) (neg2 b86)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b87 : ¬ v 87 := u5x1 (d3714 v h) b36 (neg2 b80) (neg2 b140) b142
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b130 : v 130 := u2x1 h.g10.c1428 (neg2 b212)
  exact u2x2 (d3075 v h) b134 (neg2 b130)

theorem d3722 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 51 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b80 : ¬ v 80 := u3x0 (d3721 v h) (neg2 b51) (neg2 b86)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b8 : v 8 := u2x0 (d3716 v h) (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b143 : v 143 := u5x2 (d2322 v h) b29 b108 (neg2 b86) (neg2 b90)
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b15 : v 15 := u3x2 h.g6.c899 (neg2 b143) (neg2 b77)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b18 : ¬ v 18 := u4x3 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b15)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b99 : ¬ v 99 := u3x0 h.g4.c591 (neg2 b77) b18
  have b157 : ¬ v 157 := u4x2 (d2409 v h) (neg2 b90) (neg2 b179) (neg2 b51)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  exact u5x5 (d3667 v h) b18 (neg2 b100) b157 b194 (neg2 b86)

theorem d3723 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 178 ∨ ¬ v 51 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b8 : v 8 := u2x0 (d3716 v h) (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b29 : v 29 := u3x0 (d3722 v h) (neg2 b51) (neg2 b86)
  have b32 : ¬ v 32 := u4x3 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b29)
  have b100 : ¬ v 100 := u3x0 (d2819 v h) b32 b102
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b15 : ¬ v 15 := u4x2 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b18)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b80 : ¬ v 80 := u3x0 (d3721 v h) (neg2 b51) (neg2 b86)
  have b157 : v 157 := u4x1 (d3677 v h) (neg2 b31) (neg2 b178) (neg2 b86)
  have b6 : ¬ v 6 := u4x1 h.g1.c170 (neg2 b3) (neg2 b29) (neg2 b31)
  have b30 : v 30 := u11x5 (d3277 v h) b80 b192 (neg2 b105) (neg2 b31) (neg2 b99) (neg2 b29) (neg2 b86) (neg2 b95) (neg2 b51) b6
  have b74 : v 74 := u2x1 h.g7.c981 (neg2 b157)
  exact u5x5 (d3175 v h) (neg2 b74) (neg2 b29) (neg2 b30) (neg2 b90) (neg2 b60)

theorem d3724 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 51 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b8 : v 8 := u2x0 (d3716 v h) (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b29 : v 29 := u3x0 (d3722 v h) (neg2 b51) (neg2 b86)
  have b32 : ¬ v 32 := u4x3 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b29)
  have b100 : ¬ v 100 := u3x0 (d2819 v h) b32 b102
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b15 : ¬ v 15 := u4x2 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b18)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b80 : ¬ v 80 := u3x0 (d3721 v h) (neg2 b51) (neg2 b86)
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b124 : ¬ v 124 := u3x0 h.g5.c773 (neg2 b86) b32
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b31 : ¬ v 31 := u4x0 (d3723 v h) (neg2 b178) (neg2 b51) (neg2 b86)
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b211 : v 211 := u6x1 (d3686 v h) b15 (neg2 b99) b31 (neg2 b178) (neg2 b86)
  have b155 : ¬ v 155 := u8x4 (d2418 v h) b32 b199 b247 (neg2 b86) (neg2 b178) b246 b198
  have b195 : ¬ v 195 := u4x1 (d3673 v h) (neg2 b211) (neg2 b24) (neg2 b191)
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d3725 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b8 : v 8 := u2x0 (d3716 v h) (neg2 b86)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b91 : ¬ v 91 := u5x4 (d2363 v h) (neg2 b191) b187 b186 (neg2 b95)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b80 : ¬ v 80 := u3x0 (d3721 v h) (neg2 b51) (neg2 b86)
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b29 : v 29 := u3x0 (d3722 v h) (neg2 b51) (neg2 b86)
  have b32 : ¬ v 32 := u4x3 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b29)
  have b100 : ¬ v 100 := u3x0 (d2819 v h) b32 b102
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b15 : ¬ v 15 := u4x2 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b18)
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b178 : ¬ v 178 := u3x0 (d3724 v h) (neg2 b51) (neg2 b86)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b157 : ¬ v 157 := u4x2 (d2409 v h) (neg2 b90) (neg2 b179) (neg2 b51)
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b195 : v 195 := u7x1 (d3605 v h) b32 b123 b157 b194 b158 (neg2 b86)
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b247 : ¬ v 247 := u3x0 h.g12.c1768 (neg2 b55) b32
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b21 : v 21 := u3x2 h.g8.c1218 (neg2 b191) (neg2 b58)
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b14 : ¬ v 14 := u4x1 h.g1.c144 (neg2 b8) (neg2 b18) (neg2 b21)
  exact u3x3 h.g8.c1187 (neg2 b189) (neg2 b170) b14

theorem d3726 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected z)
  have b187 : ¬ v 187 := u1x0 (d3471 v h) 
  have b191 : v 191 := u2x0 (d3638 v h) (neg2 b86)
  have b95 : v 95 := u2x0 (d3660 v h) (neg2 b86)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b8 : v 8 := u2x0 (d3716 v h) (neg2 b86)
  have b51 : ¬ v 51 := u2x0 (d3725 v h) (neg2 b86)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b178 : ¬ v 178 := u4x2 h.g13.c1909 (neg2 b61) (neg2 b95) (neg2 b191)
  have b179 : ¬ v 179 := u4x2 h.g13.c1910 (neg2 b61) (neg2 b95) (neg2 b191)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b186 : v 186 := u5x2 (d2363 v h) (neg2 b191) b187 (neg2 b95) (neg2 b91)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b18 : ¬ v 18 := u4x3 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b15)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b177 : ¬ v 177 := u4x2 h.g13.c1876 (neg2 b61) (neg2 b91) (neg2 b186)
  have b55 : ¬ v 55 := u3x1 h.g8.c1215 (neg2 b191) b18
  have b7 : ¬ v 7 := u4x1 h.g0.c12 (neg2 b5) (neg2 b6) (neg2 b8)
  have b176 : v 176 := u4x0 h.g7.c1106 b177 b178 b179
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  exact u3x3 h.g7.c1117 (neg2 b176) (neg2 b182) b7

theorem d3727 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected z)
  have b86 : ¬ v 86 := u1x0 (d3726 v h) 
  exact u2x2 h.g4.c635 (neg2 b104) b86

theorem d3728 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected z)
  have b104 : ¬ v 104 := u1x0 (d3727 v h) 
  exact u2x2 (d2711 v h) b104 (neg2 b135)

theorem d3729 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected z)
  have b104 : ¬ v 104 := u1x0 (d3727 v h) 
  exact u2x2 (d2877 v h) (neg2 b100) b104

theorem d3735 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected z)
  have b135 : ¬ v 135 := u1x0 (d3728 v h) 
  exact u2x2 h.g13.c1846 (neg2 b256) b135

theorem d3736 (v : Nat → Prop) (h : Inputs v) : v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected z
  have b100 : ¬ v 100 := u1x0 (d3729 v h) 
  exact u2x2 (d2634 v h) b60 b100

theorem d3737 (v : Nat → Prop) (h : Inputs v) : v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected z
  have b60 : v 60 := u1x0 (d3736 v h) 
  exact u2x2 h.g3.c460 (neg2 b60) b51

theorem d3740 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 := by
  apply Classical.byContradiction
  intro rejected
  have b176 : v 176 := Classical.byContradiction (fun z => rejected z)
  have b51 : v 51 := u1x0 (d3737 v h) 
  exact u2x2 h.g7.c1108 (neg2 b176) (neg2 b51)

theorem d3741 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b177 : v 177 := Classical.byContradiction (fun z => rejected z)
  have b51 : v 51 := u1x0 (d3737 v h) 
  exact u2x2 h.g8.c1122 (neg2 b177) (neg2 b51)

theorem d3743 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b186 : v 186 := Classical.byContradiction (fun z => rejected z)
  have b51 : v 51 := u1x0 (d3737 v h) 
  exact u2x2 h.g8.c1153 (neg2 b186) (neg2 b51)

theorem d3745 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 := by
  apply Classical.byContradiction
  intro rejected
  have b190 : v 190 := Classical.byContradiction (fun z => rejected z)
  have b51 : v 51 := u1x0 (d3737 v h) 
  exact u2x2 h.g8.c1198 (neg2 b190) (neg2 b51)

theorem d3747 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected z)
  have b51 : v 51 := u1x0 (d3737 v h) 
  exact u2x2 h.g9.c1243 (neg2 b194) (neg2 b51)

theorem d3749 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected z)
  have b51 : v 51 := u1x0 (d3737 v h) 
  exact u2x2 h.g9.c1288 (neg2 b198) (neg2 b51)

theorem d3754 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 := by
  apply Classical.byContradiction
  intro rejected
  have b210 : v 210 := Classical.byContradiction (fun z => rejected z)
  have b51 : v 51 := u1x0 (d3737 v h) 
  exact u2x2 h.g10.c1407 (neg2 b210) (neg2 b51)

theorem d3756 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 := by
  apply Classical.byContradiction
  intro rejected
  have b218 : v 218 := Classical.byContradiction (fun z => rejected z)
  have b51 : v 51 := u1x0 (d3737 v h) 
  exact u2x2 h.g11.c1481 (neg2 b218) (neg2 b51)

theorem d3766 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 := by
  apply Classical.byContradiction
  intro rejected
  have b250 : v 250 := Classical.byContradiction (fun z => rejected z)
  have b51 : v 51 := u1x0 (d3737 v h) 
  exact u2x2 h.g12.c1787 (neg2 b250) (neg2 b51)

theorem d3767 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 := by
  apply Classical.byContradiction
  intro rejected
  have b254 : v 254 := Classical.byContradiction (fun z => rejected z)
  have b51 : v 51 := u1x0 (d3737 v h) 
  exact u2x2 h.g12.c1825 (neg2 b254) (neg2 b51)

theorem d3768 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected z)
  have b51 : v 51 := u1x0 (d3737 v h) 
  exact u2x2 (d2650 v h) (neg2 b98) (neg2 b51)

theorem d3769 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 := by
  apply Classical.byContradiction
  intro rejected
  have b142 : v 142 := Classical.byContradiction (fun z => rejected z)
  have b51 : v 51 := u1x0 (d3737 v h) 
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  exact u3x3 h.g6.c890 (neg2 b142) (neg2 b51) b1

end Cached8101.FiveSquare
