import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSquareRup02

namespace Cached8101.FiveSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d3193 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ v 253 ∨ ¬ v 255 ∨ ¬ v 19 ∨ v 201 ∨ v 80 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b255 : v 255 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b104 : ¬ v 104 := u6x0 (d3174 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b29 : v 29 := u6x0 (d3189 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b91 : ¬ v 91 := u3x0 (d3152 v h) (neg2 b60) (neg2 b36)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b96 : ¬ v 96 := u4x0 (d3153 v h) b80 (neg2 b60) (neg2 b36)
  have b95 : ¬ v 95 := u6x0 (d3192 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b148 : ¬ v 148 := u3x0 h.g6.c932 (neg2 b79) b30
  have b37 : ¬ v 37 := u4x3 h.g2.c274 (neg2 b15) (neg2 b16) (neg2 b36)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b221 : ¬ v 221 := u3x0 h.g11.c1511 (neg2 b145) b30
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b199 : ¬ v 199 := u10x0 (d3184 v h) (neg2 b255) b221 b253 (neg2 b99) (neg2 b103) (neg2 b19) b96 (neg2 b60) (neg2 b36)
  have b87 : ¬ v 87 := u3x1 h.g6.c940 (neg2 b149) b37
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  exact u3x3 (d3074 v h) (neg2 b125) b129 b128

theorem d3194 (v : Nat → Prop) (h : Inputs v) : v 253 ∨ ¬ v 255 ∨ ¬ v 19 ∨ v 201 ∨ v 80 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b253 : ¬ v 253 := fun z => rejected (Or.inl z)
  have b255 : v 255 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u6x0 (d3189 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b91 : ¬ v 91 := u3x0 (d3152 v h) (neg2 b60) (neg2 b36)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b96 : ¬ v 96 := u4x0 (d3153 v h) b80 (neg2 b60) (neg2 b36)
  have b95 : ¬ v 95 := u6x0 (d3192 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b40 : ¬ v 40 := u4x3 h.g2.c277 (neg2 b15) (neg2 b19) (neg2 b36)
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b145 : ¬ v 145 := u8x0 (d3193 v h) b253 (neg2 b255) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  have b200 : ¬ v 200 := u3x0 h.g9.c1311 (neg2 b110) b30
  have b87 : v 87 := u2x1 h.g5.c706 (neg2 b114)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b251 : v 251 := u4x0 (d2474 v h) (neg2 b87) b250 b253
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  exact u3x3 h.g12.c1806 (neg2 b251) (neg2 b56) b40

theorem d3195 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 19 ∨ v 201 ∨ v 80 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b96 : ¬ v 96 := u4x0 (d3153 v h) b80 (neg2 b60) (neg2 b36)
  have b95 : ¬ v 95 := u6x0 (d3192 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b91 : ¬ v 91 := u3x0 (d3152 v h) (neg2 b60) (neg2 b36)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b37 : ¬ v 37 := u4x3 h.g2.c274 (neg2 b15) (neg2 b16) (neg2 b36)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b104 : ¬ v 104 := u6x0 (d3174 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b172 : ¬ v 172 := u2x0 h.g7.c1076 (neg2 b58)
  have b253 : v 253 := u7x0 (d3194 v h) (neg2 b255) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b170 : v 170 := u2x1 h.g12.c1816 (neg2 b253)
  have b145 : ¬ v 145 := u3x1 h.g12.c1818 (neg2 b253) b37
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b47 : v 47 := u3x2 h.g4.c634 (neg2 b103) (neg2 b81)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b44 : ¬ v 44 := u4x2 h.g2.c303 (neg2 b16) (neg2 b19) (neg2 b47)
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  exact u3x3 h.g5.c712 (neg2 b114) (neg2 b88) b44

theorem d3196 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 201 ∨ v 80 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b96 : ¬ v 96 := u4x0 (d3153 v h) b80 (neg2 b60) (neg2 b36)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b91 : ¬ v 91 := u3x0 (d3152 v h) (neg2 b60) (neg2 b36)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b218 : ¬ v 218 := u2x0 h.g11.c1481 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b104 : ¬ v 104 := u6x0 (d3174 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b29 : v 29 := u6x0 (d3189 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b95 : ¬ v 95 := u6x0 (d3192 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b94 : v 94 := u3x2 (d2455 v h) b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b40 : ¬ v 40 := u4x3 h.g2.c277 (neg2 b15) (neg2 b19) (neg2 b36)
  have b18 : ¬ v 18 := u4x1 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  have b22 : ¬ v 22 := u4x2 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b26)
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b33 : ¬ v 33 := u4x3 h.g2.c256 (neg2 b15) (neg2 b19) (neg2 b29)
  have b143 : ¬ v 143 := u3x0 h.g6.c900 (neg2 b78) b22
  have b148 : ¬ v 148 := u3x0 h.g6.c932 (neg2 b79) b30
  have b88 : ¬ v 88 := u6x0 (d3195 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b109 : v 109 := u7x3 (d2270 v h) (neg2 b90) b143 b108 b144 (neg2 b60) b176
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b200 : ¬ v 200 := u7x1 (d2445 v h) (neg2 b99) (neg2 b32) (neg2 b178) b95 b18 (neg2 b51)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b220 : ¬ v 220 := u3x0 h.g11.c1504 (neg2 b110) b30
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b173 : ¬ v 173 := u7x0 (d3178 v h) (neg2 b109) (neg2 b56) b220 (neg2 b29) b104 (neg2 b60)
  have b251 : ¬ v 251 := u3x0 h.g12.c1806 (neg2 b56) b40
  have b219 : ¬ v 219 := u3x0 h.g11.c1500 (neg2 b56) b33
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b221 : v 221 := u5x4 h.g11.c1479 (neg2 b79) b218 b219 b220
  have b170 : v 170 := u2x1 h.g12.c1816 (neg2 b253)
  have b35 : v 35 := u3x2 h.g11.c1515 (neg2 b221) (neg2 b170)
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b14 : ¬ v 14 := u4x1 h.g1.c174 (neg2 b3) (neg2 b29) (neg2 b35)
  exact u3x3 h.g7.c1078 (neg2 b172) (neg2 b69) b14

theorem d3197 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 94 ∨ ¬ v 69 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b13 : v 13 := u3x2 h.g7.c1077 (neg2 b172) (neg2 b51)
  have b14 : v 14 := u3x2 h.g7.c1078 (neg2 b172) (neg2 b69)
  exact u5x5 (d2257 v h) (neg2 b94) (neg2 b14) (neg2 b13) (neg2 b51) (neg2 b69)

theorem d3202 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 37 ∨ ¬ v 60 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b91 : ¬ v 91 := u3x0 (d3152 v h) (neg2 b60) (neg2 b36)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  exact u4x4 h.g2.c274 (neg2 b15) (neg2 b16) (neg2 b36) (neg2 b37)

theorem d3205 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 102 ∨ v 94 ∨ v 40 ∨ v 38 ∨ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b95 : ¬ v 95 := u3x0 h.g4.c553 (neg2 b80) b38
  have b103 : ¬ v 103 := u3x0 h.g4.c633 (neg2 b80) b40
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : ¬ v 86 := u3x1 h.g4.c559 (neg2 b96) b31
  exact u2x2 h.g4.c635 (neg2 b104) b86

theorem d3208 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 31 ∨ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr z))
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b77 : ¬ v 77 := u3x1 h.g4.c510 (neg2 b91) b16
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b95 : ¬ v 95 := u2x0 h.g4.c548 b77
  have b96 : ¬ v 96 := u3x0 h.g4.c559 (neg2 b86) b31
  exact u3x3 (d2455 v h) b95 b96 b94

theorem d3210 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 102 ∨ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr z))
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b86 : ¬ v 86 := u3x1 h.g4.c559 (neg2 b96) b31
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  exact u2x2 h.g4.c635 (neg2 b104) b86

theorem d3211 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 9 ∨ v 16 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b31 : ¬ v 31 := u4x3 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b29)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b60 : v 60 := u3x0 (d3208 v h) b31 b16
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b94 : ¬ v 94 := u3x0 h.g4.c542 (neg2 b51) b5
  have b102 : ¬ v 102 := u3x0 h.g4.c622 (neg2 b51) b9
  have b96 : ¬ v 96 := u3x0 (d3210 v h) b102 b31
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b79 : ¬ v 79 := u3x1 h.g4.c552 (neg2 b95) b31
  have b91 : ¬ v 91 := u3x0 h.g4.c510 (neg2 b77) b16
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d3212 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 109 ∨ ¬ v 60 ∨ v 31 ∨ v 102 ∨ v 94 ∨ v 177 ∨ v 176 ∨ v 9 ∨ ¬ v 19 ∨ ¬ v 15 ∨ ¬ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b38 : ¬ v 38 := u4x3 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b36)
  have b40 : ¬ v 40 := u4x3 h.g2.c277 (neg2 b15) (neg2 b19) (neg2 b36)
  have b80 : ¬ v 80 := u6x0 (d3205 v h) b102 b94 b40 b38 b31
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b201 : v 201 := u5x1 (d3196 v h) (neg2 b19) b80 (neg2 b60) (neg2 b36)
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : ¬ v 179 := u3x0 h.g8.c1140 (neg2 b160) b9
  exact u4x4 h.g7.c1106 b176 b177 b178 b179

theorem d3213 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 211 ∨ ¬ v 77 ∨ ¬ v 51 ∨ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b91 : ¬ v 91 := u3x0 h.g4.c510 (neg2 b77) b16
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  exact u3x3 h.g10.c1437 (neg2 b213) (neg2 b145) b16

theorem d3214 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 247 ∨ ¬ v 86 ∨ ¬ v 51 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  exact u3x3 h.g12.c1779 (neg2 b249) (neg2 b140) b29

theorem d3215 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 152 ∨ v 94 ∨ ¬ v 51 ∨ v 29 ∨ v 9 ∨ ¬ v 19 ∨ v 16 ∨ ¬ v 15 ∨ ¬ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b102 : ¬ v 102 := u3x0 h.g4.c622 (neg2 b51) b9
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b10 : ¬ v 10 := u4x1 h.g1.c130 (neg2 b3) (neg2 b15) (neg2 b19)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b60 : v 60 := u3x0 (d3208 v h) b31 b16
  have b96 : ¬ v 96 := u3x0 (d3210 v h) b102 b31
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b79 : ¬ v 79 := u3x1 h.g4.c552 (neg2 b95) b31
  have b91 : ¬ v 91 := u3x0 h.g4.c510 (neg2 b77) b16
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b36 : ¬ v 36 := u13x0 (d3212 v h) b109 (neg2 b60) b31 b102 b94 b177 b176 b9 (neg2 b19) (neg2 b15) (neg2 b6) (neg2 b3)
  have b80 : v 80 := u5x0 (d3214 v h) b247 (neg2 b86) (neg2 b51) b29
  have b143 : ¬ v 143 := u3x0 h.g6.c902 (neg2 b80) b36
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b33 : v 33 := u3x2 h.g12.c1783 (neg2 b249) (neg2 b160)
  have b189 : ¬ v 189 := u3x0 h.g8.c1185 (neg2 b160) b10
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b21 : ¬ v 21 := u4x1 h.g2.c272 (neg2 b19) (neg2 b33) (neg2 b35)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b213 : ¬ v 213 := u3x0 h.g10.c1441 (neg2 b170) b21
  have b212 : ¬ v 212 := u3x0 h.g10.c1430 (neg2 b110) b16
  exact u5x5 h.g10.c1405 (neg2 b77) b210 b211 b212 b213

theorem d3216 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 60 ∨ ¬ v 90 ∨ v 148 ∨ ¬ v 95 ∨ ¬ v 104 ∨ ¬ v 31 ∨ ¬ v 51 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b247 : v 247 := u5x1 (d3214 v h) b80 (neg2 b86) (neg2 b51) b29
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b143 : v 143 := u5x2 (d2322 v h) b29 b108 (neg2 b86) (neg2 b90)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b33 : v 33 := u6x0 (d3092 v h) b128 b198 b201 (neg2 b247) (neg2 b86)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b47 : ¬ v 47 := u4x3 h.g3.c412 (neg2 b31) (neg2 b33) (neg2 b45)
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b88 : ¬ v 88 := u3x1 h.g4.c641 (neg2 b104) b47
  exact u2x2 h.g6.c934 (neg2 b149) b88

theorem d3217 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ v 192 ∨ ¬ v 38 ∨ ¬ v 77 ∨ ¬ v 86 ∨ ¬ v 31 ∨ ¬ v 51 ∨ v 17 ∨ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b91 : ¬ v 91 := u3x0 h.g4.c510 (neg2 b77) b16
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b193 : ¬ v 193 := u3x0 h.g9.c1228 (neg2 b145) b16
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b37 : ¬ v 37 := u4x2 h.g3.c385 (neg2 b30) (neg2 b31) (neg2 b38)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b87 : ¬ v 87 := u3x1 h.g6.c940 (neg2 b149) b37
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  exact u5x5 (d3213 v h) b87 b211 (neg2 b77) (neg2 b51) b16

theorem d3218 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 165 ∨ ¬ v 30 ∨ ¬ v 87 ∨ ¬ v 38 ∨ ¬ v 31 ∨ ¬ v 51 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b11 : ¬ v 11 := u4x1 h.g0.c73 (neg2 b2) (neg2 b30) (neg2 b34)
  have b41 : ¬ v 41 := u4x3 h.g3.c392 (neg2 b31) (neg2 b34) (neg2 b38)
  have b167 : ¬ v 167 := u3x0 h.g7.c1045 (neg2 b51) b11
  have b169 : ¬ v 169 := u3x0 h.g7.c1065 (neg2 b87) b41
  exact u3x3 (d2470 v h) b169 (neg2 b165) b167

theorem d3219 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 87 ∨ v 248 ∨ v 200 ∨ ¬ v 38 ∨ ¬ v 86 ∨ ¬ v 31 ∨ ¬ v 51 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b34 : ¬ v 34 := u8x0 (d3218 v h) (neg2 b165) (neg2 b30) (neg2 b87) (neg2 b38) (neg2 b31) (neg2 b51) (neg2 b2)
  have b201 : ¬ v 201 := u3x0 h.g9.c1321 (neg2 b165) b34
  have b249 : ¬ v 249 := u3x0 h.g12.c1784 (neg2 b165) b34
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  exact u3x3 h.g12.c1769 (neg2 b247) (neg2 b56) b33

theorem d3220 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 104 ∨ ¬ v 31 ∨ ¬ v 51 ∨ v 29 ∨ v 17 ∨ v 16 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b62 : ¬ v 62 := u3x0 h.g4.c479 (neg2 b86) b29
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b75 : ¬ v 75 := u3x1 h.g4.c549 (neg2 b95) b5
  have b91 : ¬ v 91 := u3x0 h.g4.c510 (neg2 b77) b16
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b153 : ¬ v 153 := u3x0 h.g6.c961 (neg2 b77) b17
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b80 : v 80 := u9x0 (d3216 v h) (neg2 b60) (neg2 b90) b148 (neg2 b95) (neg2 b104) (neg2 b31) (neg2 b51) b29
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b36 : ¬ v 36 := u4x2 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b38)
  have b143 : ¬ v 143 := u3x0 h.g6.c902 (neg2 b80) b36
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b115 : ¬ v 115 := u3x1 h.g8.c1131 (neg2 b178) b5
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b145 : ¬ v 145 := u9x0 (d3217 v h) b192 (neg2 b38) (neg2 b77) (neg2 b86) (neg2 b31) (neg2 b51) b17 b16
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  have b212 : ¬ v 212 := u3x0 h.g10.c1430 (neg2 b110) b16
  have b87 : v 87 := u2x1 h.g5.c706 (neg2 b114)
  have b30 : v 30 := u3x2 h.g5.c711 (neg2 b114) (neg2 b86)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b33 : ¬ v 33 := u4x1 h.g3.c391 (neg2 b31) (neg2 b38) (neg2 b40)
  have b165 : ¬ v 165 := u11x0 (d3219 v h) b33 (neg2 b30) (neg2 b87) b248 b200 (neg2 b38) (neg2 b86) (neg2 b31) (neg2 b51) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g10.c1435 b165
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b54 : ¬ v 54 := u3x1 h.g10.c1424 (neg2 b211) b17
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b154 : v 154 := u4x1 (d2467 v h) b152 (neg2 b150) b153
  have b24 : v 24 := u3x0 (d2370 v h) (neg2 b154) (neg2 b95)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b26 : ¬ v 26 := u4x1 h.g3.c349 (neg2 b24) (neg2 b38) (neg2 b40)
  have b78 : ¬ v 78 := u5x4 (d2651 v h) b22 b29 (neg2 b90) (neg2 b86)
  have b85 : ¬ v 85 := u3x1 h.g4.c639 (neg2 b104) b26
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b100 : ¬ v 100 := u2x0 h.g4.c595 b85
  exact u3x3 (d2456 v h) b100 b99 b98

theorem d3222 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 90 ∨ ¬ v 80 ∨ ¬ v 60 ∨ v 157 ∨ v 8 ∨ v 25 ∨ ¬ v 96 ∨ ¬ v 104 ∨ v 162 ∨ ¬ v 51 ∨ v 10 ∨ ¬ v 19 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b188 : v 188 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b179 : ¬ v 179 := u4x2 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b188)
  have b125 : ¬ v 125 := u3x1 h.g8.c1178 (neg2 b188) b10
  have b120 : ¬ v 120 := u3x1 h.g8.c1177 (neg2 b188) b8
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b243 : v 243 := u7x1 (d2493 v h) (neg2 b15) (neg2 b105) (neg2 b96) (neg2 b85) (neg2 b69) (neg2 b51)
  have b55 : ¬ v 55 := u3x1 h.g12.c1731 (neg2 b243) b25
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b158 : v 158 := u4x0 (d2468 v h) (neg2 b155) b159 b157
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b39 : v 39 := u3x2 h.g7.c995 (neg2 b158) (neg2 b80)
  have b40 : v 40 := u3x2 h.g7.c1026 (neg2 b163) (neg2 b80)
  exact u4x4 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b39) (neg2 b40)

theorem d3223 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 80 ∨ ¬ v 60 ∨ v 8 ∨ ¬ v 96 ∨ v 144 ∨ ¬ v 104 ∨ ¬ v 31 ∨ ¬ v 51 ∨ v 10 ∨ ¬ v 19 ∨ ¬ v 15 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b7 : ¬ v 7 := u4x1 h.g0.c24 (neg2 b1) (neg2 b15) (neg2 b18)
  have b157 : ¬ v 157 := u3x0 h.g7.c983 (neg2 b51) b7
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b9 : ¬ v 9 := u4x1 h.g0.c25 (neg2 b1) (neg2 b15) (neg2 b19)
  have b102 : ¬ v 102 := u3x0 h.g4.c622 (neg2 b51) b9
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b1) (neg2 b2) (neg2 b15)
  have b149 : ¬ v 149 := u3x0 h.g6.c937 (neg2 b84) b16
  have b162 : ¬ v 162 := u3x0 h.g7.c1014 (neg2 b51) b9
  have b226 : ¬ v 226 := u2x0 h.g11.c1556 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b188 : ¬ v 188 := u14x0 (d3222 v h) (neg2 b90) (neg2 b80) (neg2 b60) b157 b8 b25 (neg2 b96) (neg2 b104) b162 (neg2 b51) b10 (neg2 b19) (neg2 b15)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b160 : ¬ v 160 := u3x1 h.g8.c1185 (neg2 b189) b10
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b37 : v 37 := u3x2 h.g6.c933 (neg2 b148) (neg2 b80)
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b36 : ¬ v 36 := u4x2 h.g0.c85 (neg2 b1) (neg2 b2) (neg2 b37)
  have b57 : v 57 := u2x1 h.g11.c1569 (neg2 b227)
  have b143 : ¬ v 143 := u3x0 h.g6.c902 (neg2 b80) b36
  have b199 : ¬ v 199 := u7x0 (d2792 v h) (neg2 b57) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  exact u3x3 h.g8.c1133 (neg2 b178) (neg2 b125) b9

theorem d3224 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 208 ∨ v 129 ∨ v 164 ∨ v 114 ∨ v 162 ∨ v 206 ∨ v 198 ∨ v 186 ∨ v 10 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b163 : ¬ v 163 := u3x0 h.g7.c1022 (neg2 b76) b10
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b128 : ¬ v 128 := u3x0 h.g5.c794 (neg2 b76) b10
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b207 : ¬ v 207 := u3x0 h.g10.c1389 (neg2 b56) b10
  have b187 : ¬ v 187 := u3x0 h.g8.c1171 (neg2 b56) b10
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : ¬ v 145 := u3x1 h.g10.c1400 (neg2 b209) b4
  exact u2x2 h.g8.c1181 (neg2 b189) b145

theorem d3225 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 15 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b1) (neg2 b2) (neg2 b15)
  have b9 : ¬ v 9 := u4x1 h.g0.c25 (neg2 b1) (neg2 b15) (neg2 b19)
  have b29 : ¬ v 29 := u7x0 (d3211 v h) b9 b16 (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b94 : ¬ v 94 := u3x0 h.g4.c542 (neg2 b51) b5
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b31 : v 31 := u11x0 (d3215 v h) b152 b94 (neg2 b51) b29 b9 (neg2 b19) b16 (neg2 b15) (neg2 b6) (neg2 b3)
  have b162 : ¬ v 162 := u3x0 h.g7.c1014 (neg2 b51) b9
  have b102 : ¬ v 102 := u3x0 h.g4.c622 (neg2 b51) b9
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b10 : ¬ v 10 := u4x1 h.g1.c130 (neg2 b3) (neg2 b15) (neg2 b19)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b95 : ¬ v 95 := u11x0 (d3220 v h) (neg2 b104) (neg2 b31) (neg2 b51) b29 b17 b16 b5 (neg2 b6) (neg2 b3) (neg2 b2)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b114 : ¬ v 114 := u3x0 h.g5.c709 (neg2 b84) b16
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b8 : ¬ v 8 := u4x1 h.g1.c180 (neg2 b6) (neg2 b31) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b76 : ¬ v 76 := u11x0 (d3224 v h) b208 b129 b164 b114 b162 b206 b198 b186 b10 b4
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b80 : ¬ v 80 := u14x1 (d3223 v h) (neg2 b90) (neg2 b60) b8 (neg2 b96) b144 (neg2 b104) (neg2 b31) (neg2 b51) b10 (neg2 b19) (neg2 b15) (neg2 b2) (neg2 b1)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b247 : v 247 := u5x1 (d3214 v h) b80 (neg2 b86) (neg2 b51) b29
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b201 : v 201 := u6x3 (d3092 v h) b33 b128 b198 (neg2 b247) (neg2 b86)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  exact u3x3 h.g8.c1140 (neg2 b179) (neg2 b160) b9

theorem d3226 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 212 ∨ ¬ v 87 ∨ v 192 ∨ v 196 ∨ v 216 ∨ ¬ v 95 ∨ ¬ v 99 ∨ ¬ v 103 ∨ ¬ v 51 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b197 : ¬ v 197 := u4x2 h.g14.c2150 (neg2 b99) (neg2 b103) (neg2 b199)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b170 : ¬ v 170 := u10x3 (d3167 v h) (neg2 b195) b216 (neg2 b56) b192 b212 (neg2 b95) (neg2 b99) (neg2 b19) (neg2 b51)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b251 : v 251 := u4x0 (d2474 v h) (neg2 b87) b250 b253
  have b39 : v 39 := u3x2 h.g12.c1805 (neg2 b251) (neg2 b55)
  have b40 : v 40 := u3x2 h.g12.c1806 (neg2 b251) (neg2 b56)
  exact u4x4 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b39) (neg2 b40)

theorem d3227 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ v 192 ∨ v 196 ∨ v 216 ∨ v 200 ∨ ¬ v 109 ∨ v 163 ∨ ¬ v 95 ∨ ¬ v 99 ∨ ¬ v 103 ∨ v 162 ∨ ¬ v 51 ∨ ¬ v 19 ∨ v 16 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  have b212 : ¬ v 212 := u3x0 h.g10.c1430 (neg2 b110) b16
  have b199 : ¬ v 199 := u11x0 (d3226 v h) b212 (neg2 b87) b192 b196 b216 (neg2 b95) (neg2 b99) (neg2 b103) (neg2 b51) (neg2 b19)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b164 : v 164 := u4x3 (d2469 v h) (neg2 b160) b162 b163
  have b88 : v 88 := u2x1 h.g7.c1027 (neg2 b164)
  have b44 : v 44 := u3x2 h.g5.c712 (neg2 b114) (neg2 b88)
  have b43 : v 43 := u3x2 h.g5.c681 (neg2 b109) (neg2 b88)
  exact u4x4 h.g0.c106 (neg2 b1) (neg2 b2) (neg2 b43) (neg2 b44)

theorem d3228 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 163 ∨ v 22 ∨ ¬ v 99 ∨ v 256 ∨ ¬ v 103 ∨ v 162 ∨ ¬ v 51 ∨ v 29 ∨ ¬ v 19 ∨ v 16 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b91 : ¬ v 91 := u2x1 (d2417 v h) (neg2 b103)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b94 : ¬ v 94 := u3x0 h.g4.c542 (neg2 b51) b5
  have b96 : ¬ v 96 := u2x0 h.g13.c2124 (neg2 b103)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b108 : ¬ v 108 := u3x0 h.g5.c673 (neg2 b79) b29
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b115 : ¬ v 115 := u3x1 h.g8.c1131 (neg2 b178) b5
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b110 : ¬ v 110 := u16x0 (d3227 v h) b192 b196 b216 b200 (neg2 b109) b163 (neg2 b95) (neg2 b99) (neg2 b103) b162 (neg2 b51) (neg2 b19) b16 (neg2 b2) (neg2 b1)
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b193 : ¬ v 193 := u3x0 h.g9.c1228 (neg2 b145) b16
  have b88 : v 88 := u2x1 h.g6.c934 (neg2 b149)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b43 : v 43 := u3x2 h.g5.c681 (neg2 b109) (neg2 b88)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b45 : v 45 := u3x2 h.g13.c1842 (neg2 b255) (neg2 b54)
  exact u4x4 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b43) (neg2 b45)

theorem d3229 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 15 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b1) (neg2 b2) (neg2 b15)
  have b9 : ¬ v 9 := u4x1 h.g0.c25 (neg2 b1) (neg2 b15) (neg2 b19)
  have b29 : ¬ v 29 := u7x0 (d3211 v h) b9 b16 (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b94 : ¬ v 94 := u3x0 h.g4.c542 (neg2 b51) b5
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b102 : ¬ v 102 := u3x0 h.g4.c622 (neg2 b51) b9
  have b162 : ¬ v 162 := u3x0 h.g7.c1014 (neg2 b51) b9
  have b31 : v 31 := u11x0 (d3215 v h) b152 b94 (neg2 b51) b29 b9 (neg2 b19) b16 (neg2 b15) (neg2 b6) (neg2 b3)
  have b104 : ¬ v 104 := u8x0 (d3225 v h) (neg2 b51) (neg2 b19) (neg2 b15) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b135 : ¬ v 135 := u2x1 (d2711 v h) b104
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b96 : ¬ v 96 := u2x0 h.g13.c2124 (neg2 b103)
  have b91 : ¬ v 91 := u2x1 (d2417 v h) (neg2 b103)
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b143 : ¬ v 143 := u3x0 h.g6.c901 (neg2 b79) b29
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b22 : ¬ v 22 := u4x2 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b26)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b80 : ¬ v 80 := u3x1 (d3036 v h) b104 (neg2 b95)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b163 : ¬ v 163 := u3x0 h.g7.c1025 (neg2 b79) b33
  have b178 : ¬ v 178 := u15x0 (d3228 v h) b163 b22 (neg2 b99) b256 (neg2 b103) b162 (neg2 b51) b29 (neg2 b19) b16 (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b217 : ¬ v 217 := u3x0 h.g10.c1473 (neg2 b140) b22
  have b36 : ¬ v 36 := u5x4 (d3196 v h) (neg2 b19) b201 b80 (neg2 b60)
  have b87 : v 87 := u6x4 (d3079 v h) (neg2 b69) b197 (neg2 b78) b25 b217
  exact u3x3 h.g6.c909 (neg2 b144) (neg2 b87) b36

theorem d3230 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 60 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b36 : v 36 := u3x2 h.g4.c473 (neg2 b61) (neg2 b80)
  exact u4x4 h.g0.c85 (neg2 b1) (neg2 b2) (neg2 b36) (neg2 b37)

theorem d3231 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 201 ∨ v 186 ∨ v 208 ∨ v 129 ∨ v 114 ∨ ¬ v 76 ∨ v 164 ∨ v 10 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b128 : ¬ v 128 := u3x0 h.g5.c794 (neg2 b76) b10
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b198 : ¬ v 198 := u2x0 h.g9.c1294 (neg2 b74)
  have b206 : ¬ v 206 := u2x0 h.g10.c1376 (neg2 b74)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b162 : v 162 := u11x5 (d3224 v h) (neg2 b76) b208 b129 b164 b114 b206 b198 b186 b10 b4
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  exact u2x2 h.g7.c1013 (neg2 b162) (neg2 b56)

theorem d3232 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 186 ∨ v 208 ∨ v 188 ∨ v 169 ∨ v 149 ∨ v 8 ∨ ¬ v 76 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b147 : ¬ v 147 := u2x0 h.g6.c919 b74
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  have b206 : v 206 := u5x1 h.g10.c1368 (neg2 b76) b207 b208 b209
  exact u3x3 h.g10.c1380 (neg2 b206) (neg2 b182) b8

theorem d3233 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ v 208 ∨ v 129 ∨ v 169 ∨ v 149 ∨ v 114 ∨ v 8 ∨ ¬ v 76 ∨ v 164 ∨ v 10 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b186 : ¬ v 186 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b74 : v 74 := u9x0 (d3232 v h) b186 b208 b188 b169 b149 b8 (neg2 b76) b4
  have b206 : ¬ v 206 := u2x0 h.g10.c1376 (neg2 b74)
  have b201 : v 201 := u10x1 (d3231 v h) (neg2 b74) b186 b208 b129 b114 (neg2 b76) b164 b10 b4
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b209 : ¬ v 209 := u3x0 h.g10.c1403 (neg2 b160) b10
  have b189 : ¬ v 189 := u3x0 h.g8.c1185 (neg2 b160) b10
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b53 : ¬ v 53 := u3x1 h.g10.c1386 (neg2 b207) b4
  exact u2x2 h.g8.c1166 (neg2 b187) b53

theorem d3234 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 129 ∨ v 4 ∨ v 169 ∨ v 149 ∨ v 114 ∨ v 8 ∨ ¬ v 76 ∨ v 164 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b186 : v 186 := u11x0 (d3233 v h) b208 b129 b169 b149 b114 b8 (neg2 b76) b164 b10 b4
  have b180 : v 180 := u2x1 h.g8.c1152 (neg2 b186)
  have b74 : ¬ v 74 := u2x1 h.g8.c1159 (neg2 b186)
  have b183 : ¬ v 183 := u3x1 h.g8.c1163 (neg2 b186) b10
  have b206 : ¬ v 206 := u3x0 h.g10.c1378 (neg2 b180) b4
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b56 : v 56 := u2x1 h.g9.c1278 b183
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b207 : ¬ v 207 := u3x0 h.g10.c1389 (neg2 b56) b10
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  exact u5x5 h.g10.c1368 (neg2 b76) b206 b207 b208 b209

theorem d3235 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 15 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b1) (neg2 b2) (neg2 b15)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b10 : ¬ v 10 := u4x1 h.g1.c130 (neg2 b3) (neg2 b15) (neg2 b19)
  have b51 : ¬ v 51 := u7x0 (d3229 v h) (neg2 b19) (neg2 b15) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b31 : v 31 := u3x1 (d3208 v h) b60 b16
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b77 : ¬ v 77 := u3x1 h.g4.c510 (neg2 b91) b16
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b8 : ¬ v 8 := u4x1 h.g1.c180 (neg2 b6) (neg2 b31) (neg2 b32)
  have b95 : ¬ v 95 := u2x0 h.g4.c548 b77
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b114 : ¬ v 114 := u3x0 h.g5.c709 (neg2 b84) b16
  have b149 : ¬ v 149 := u3x0 h.g6.c937 (neg2 b84) b16
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  exact u10x10 (d3234 v h) b208 b129 b4 b169 b149 b114 b8 (neg2 b76) b164 b10

theorem d3236 (v : Nat → Prop) (h : Inputs v) : v 104 ∨ v 19 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : ¬ v 104 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b94 : ¬ v 94 := u3x0 h.g4.c542 (neg2 b51) b5
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b77 : ¬ v 77 := u3x1 h.g4.c631 (neg2 b103) b19
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  exact u2x2 h.g4.c548 (neg2 b95) b77

theorem d3237 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 104 ∨ v 17 ∨ v 16 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  exact u11x11 (d3220 v h) (neg2 b95) (neg2 b104) (neg2 b31) (neg2 b51) b29 b17 b16 b5 (neg2 b6) (neg2 b3) (neg2 b2)

theorem d3238 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 40 ∨ v 247 ∨ v 211 ∨ v 199 ∨ v 142 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 86 ∨ v 19 ∨ v 16 ∨ ¬ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b91 : ¬ v 91 := u3x0 h.g4.c510 (neg2 b77) b16
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b80 : v 80 := u5x0 (d3214 v h) b247 (neg2 b86) (neg2 b51) b29
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b36 : ¬ v 36 := u4x2 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b38)
  have b10 : ¬ v 10 := u4x1 h.g1.c202 (neg2 b6) (neg2 b38) (neg2 b40)
  have b143 : ¬ v 143 := u3x0 h.g6.c902 (neg2 b80) b36
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b189 : ¬ v 189 := u3x0 h.g8.c1185 (neg2 b160) b10
  have b213 : ¬ v 213 := u3x0 h.g10.c1440 (neg2 b160) b19
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  exact u3x3 h.g10.c1430 (neg2 b212) (neg2 b110) b16

theorem d3239 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 15 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : ¬ v 19 := u6x0 (d3235 v h) (neg2 b15) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b104 : v 104 := u3x0 (d3236 v h) b19 b5
  have b84 : ¬ v 84 := u3x1 h.g4.c638 (neg2 b104) b19
  have b96 : ¬ v 96 := u2x0 h.g4.c555 b84
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b1) (neg2 b2) (neg2 b15)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b94 : ¬ v 94 := u3x0 h.g4.c542 (neg2 b51) b5
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b75 : ¬ v 75 := u3x1 h.g4.c549 (neg2 b95) b5
  have b91 : ¬ v 91 := u3x0 h.g4.c510 (neg2 b77) b16
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b31 : ¬ v 31 := u10x0 (d3237 v h) (neg2 b95) (neg2 b51) (neg2 b104) b17 b16 b5 (neg2 b6) (neg2 b3) (neg2 b2)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b87 : v 87 := u5x0 (d3213 v h) b211 (neg2 b77) (neg2 b51) b16
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b29 : v 29 := u13x0 (d3238 v h) (neg2 b40) b247 b211 b199 b142 (neg2 b95) (neg2 b51) (neg2 b86) b19 b16 (neg2 b6) (neg2 b3)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d3240 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b1) (neg2 b2) (neg2 b15)
  have b19 : ¬ v 19 := u6x0 (d3235 v h) (neg2 b15) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b104 : v 104 := u3x0 (d3236 v h) b19 b5
  have b84 : ¬ v 84 := u3x1 h.g4.c638 (neg2 b104) b19
  have b96 : ¬ v 96 := u2x0 h.g4.c555 b84
  have b51 : ¬ v 51 := u6x0 (d3239 v h) (neg2 b15) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b77 : ¬ v 77 := u3x1 h.g4.c510 (neg2 b91) b16
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  exact u2x2 h.g4.c548 (neg2 b95) b77

theorem d3241 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 25 ∨ v 22 ∨ v 143 ∨ v 142 ∨ ¬ v 69 ∨ v 29 ∨ v 80 ∨ ¬ v 78 ∨ ¬ v 60 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b217 : ¬ v 217 := u3x0 h.g10.c1473 (neg2 b140) b22
  have b36 : ¬ v 36 := u5x4 (d3196 v h) (neg2 b19) b201 b80 (neg2 b60)
  have b87 : v 87 := u6x4 (d3079 v h) (neg2 b69) b197 (neg2 b78) b25 b217
  exact u3x3 h.g6.c909 (neg2 b144) (neg2 b87) b36

theorem d3242 (v : Nat → Prop) (h : Inputs v) : v 104 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : ¬ v 104 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : ¬ v 15 := u5x0 (d3240 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b19 : v 19 := u3x1 (d3236 v h) b104 b5
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b94 : ¬ v 94 := u3x0 h.g4.c542 (neg2 b51) b5
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b91 : ¬ v 91 := u2x1 (d2417 v h) (neg2 b103)
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b80 : ¬ v 80 := u3x1 (d3036 v h) b104 (neg2 b95)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b162 : ¬ v 162 := u3x0 h.g7.c1015 (neg2 b69) b10
  have b163 : ¬ v 163 := u3x0 h.g7.c1025 (neg2 b79) b33
  have b140 : ¬ v 140 := u11x0 (d3241 v h) b25 b22 b143 b142 (neg2 b69) b29 b80 (neg2 b78) (neg2 b60) (neg2 b19)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b199 : ¬ v 199 := u11x0 (d3226 v h) b212 (neg2 b87) b192 b196 b216 (neg2 b95) (neg2 b99) (neg2 b103) (neg2 b51) (neg2 b19)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b189 : ¬ v 189 := u3x0 h.g8.c1185 (neg2 b160) b10
  have b164 : v 164 := u4x3 (d2469 v h) (neg2 b160) b162 b163
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b88 : v 88 := u2x1 h.g7.c1027 (neg2 b164)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b43 : v 43 := u3x2 h.g5.c681 (neg2 b109) (neg2 b88)
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  have b44 : ¬ v 44 := u4x3 h.g0.c106 (neg2 b1) (neg2 b2) (neg2 b43)
  exact u3x3 h.g5.c712 (neg2 b114) (neg2 b88) b44

theorem d3243 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 140 ∨ ¬ v 91 ∨ v 29 ∨ ¬ v 31 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 86 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b32 : ¬ v 32 := u4x3 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b31)
  have b22 : ¬ v 22 := u4x2 h.g0.c43 (neg2 b1) (neg2 b2) (neg2 b23)
  have b30 : ¬ v 30 := u4x2 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b31)
  have b247 : v 247 := u5x1 (d3214 v h) b80 (neg2 b86) (neg2 b51) b29
  have b55 : ¬ v 55 := u3x1 h.g12.c1768 (neg2 b247) b32
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b189 : v 189 := u6x1 (d3069 v h) b30 (neg2 b247) b113 (neg2 b86) b186
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b196 : ¬ v 196 := u4x3 h.g13.c2031 (neg2 b91) (neg2 b99) (neg2 b189)
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d3244 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : ¬ v 15 := u5x0 (d3240 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b104 : v 104 := u5x0 (d3242 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b90 : ¬ v 90 := u5x4 (d2322 v h) b29 b108 b143 (neg2 b86)
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b99 : ¬ v 99 := u11x0 (d3243 v h) (neg2 b140) (neg2 b91) b29 (neg2 b31) (neg2 b95) (neg2 b51) (neg2 b86) (neg2 b6) (neg2 b2) (neg2 b1)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g1.c180 (neg2 b6) (neg2 b31) (neg2 b32)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b114 : ¬ v 114 := u3x0 h.g5.c710 (neg2 b85) b23
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b187 : v 187 := u6x0 (d3063 v h) b188 b193 (neg2 b95) (neg2 b91) (neg2 b51)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b195 : ¬ v 195 := u3x0 h.g9.c1259 (neg2 b53) b23
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  exact u4x4 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197) (neg2 b200)

theorem d3245 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 143 ∨ v 108 ∨ ¬ v 77 ∨ v 186 ∨ ¬ v 86 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inl z))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b91 : ¬ v 91 := u3x0 h.g4.c510 (neg2 b77) b16
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d3246 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 18 ∨ ¬ v 99 ∨ v 114 ∨ ¬ v 90 ∨ ¬ v 60 ∨ v 108 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b188 : v 188 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b179 : ¬ v 179 := u4x2 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b188)
  have b113 : v 113 := u3x2 (d3071 v h) (neg2 b110) b114
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b80 : v 80 := u2x1 h.g5.c699 (neg2 b113)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b40 : ¬ v 40 := u4x3 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b39)
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  exact u3x3 h.g4.c640 (neg2 b104) (neg2 b87) b40

theorem d3247 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 30 ∨ ¬ v 90 ∨ v 9 ∨ ¬ v 16 ∨ v 31 ∨ ¬ v 60 ∨ v 143 ∨ v 108 ∨ ¬ v 95 ∨ v 152 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b188 : ¬ v 188 := u10x0 (d3246 v h) (neg2 b18) (neg2 b99) b114 (neg2 b90) (neg2 b60) b108 (neg2 b51) (neg2 b19) (neg2 b104)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b23 : v 23 := u3x2 h.g6.c931 (neg2 b148) (neg2 b78)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b47 : ¬ v 47 := u4x3 h.g2.c310 (neg2 b18) (neg2 b19) (neg2 b46)
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  have b88 : ¬ v 88 := u3x1 h.g4.c641 (neg2 b104) b47
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  exact u3x3 h.g8.c1133 (neg2 b178) (neg2 b125) b9

theorem d3248 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 157 ∨ v 23 ∨ ¬ v 32 ∨ ¬ v 100 ∨ v 114 ∨ ¬ v 29 ∨ ¬ v 90 ∨ v 119 ∨ v 154 ∨ ¬ v 60 ∨ v 108 ∨ ¬ v 95 ∨ v 152 ∨ v 194 ∨ v 190 ∨ v 177 ∨ v 176 ∨ ¬ v 19 ∨ ¬ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b188 : v 188 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b179 : ¬ v 179 := u4x2 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b188)
  have b113 : v 113 := u3x2 (d3071 v h) (neg2 b110) b114
  have b196 : ¬ v 196 := u3x0 h.g9.c1266 (neg2 b110) b23
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b80 : v 80 := u2x1 h.g5.c699 (neg2 b113)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b25 : ¬ v 25 := u4x1 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b17 : ¬ v 17 := u4x0 h.g2.c286 (neg2 b19) (neg2 b38) (neg2 b40)
  have b18 : ¬ v 18 := u4x0 h.g2.c289 (neg2 b19) (neg2 b39) (neg2 b40)
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  have b158 : ¬ v 158 := u3x0 h.g7.c992 (neg2 b77) b18
  have b55 : ¬ v 55 := u3x1 h.g8.c1215 (neg2 b191) b18
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d3249 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 43 ∨ ¬ v 81 ∨ v 197 ∨ v 201 ∨ v 7 ∨ ¬ v 85 ∨ ¬ v 29 ∨ v 9 ∨ v 108 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b226 : ¬ v 226 := u2x0 h.g11.c1556 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b125 : ¬ v 125 := u3x1 h.g8.c1133 (neg2 b178) b9
  have b120 : ¬ v 120 := u3x1 h.g8.c1132 (neg2 b178) b7
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b228 : ¬ v 228 := u3x0 h.g11.c1578 (neg2 b105) b43
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b57 : v 57 := u2x1 h.g11.c1569 (neg2 b227)
  have b27 : v 27 := u3x2 h.g9.c1262 (neg2 b195) (neg2 b57)
  have b34 : v 34 := u3x2 h.g9.c1307 (neg2 b199) (neg2 b57)
  exact u4x4 h.g2.c320 (neg2 b22) (neg2 b27) (neg2 b29) (neg2 b34)

theorem d3250 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b104 : v 104 := u5x0 (d3242 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b15 : ¬ v 15 := u5x0 (d3240 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b16 : v 16 := u8x0 (d3245 v h) b143 b108 (neg2 b77) b186 (neg2 b86) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c30 (neg2 b2) (neg2 b16) (neg2 b19)
  have b31 : ¬ v 31 := u8x0 (d3244 v h) (neg2 b95) (neg2 b51) (neg2 b19) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b61 : ¬ v 61 := u3x0 h.g4.c470 (neg2 b77) b15
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b99 : ¬ v 99 := u14x0 (d3247 v h) b30 (neg2 b90) b9 (neg2 b16) b31 (neg2 b60) b143 b108 (neg2 b95) b152 (neg2 b51) (neg2 b19) (neg2 b104)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b7 : ¬ v 7 := u4x1 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b32)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b157 : ¬ v 157 := u3x0 h.g7.c984 (neg2 b69) b8
  have b188 : ¬ v 188 := u20x0 (d3248 v h) b157 b23 (neg2 b32) (neg2 b100) b114 (neg2 b29) (neg2 b90) b119 b154 (neg2 b60) b108 (neg2 b95) b152 b194 b190 b177 b176 (neg2 b19) (neg2 b104)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b197 : ¬ v 197 := u3x0 h.g9.c1273 (neg2 b145) b23
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b43 : ¬ v 43 := u4x2 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b45)
  have b178 : ¬ v 178 := u11x0 (d3249 v h) b43 (neg2 b81) b197 b201 b7 (neg2 b85) (neg2 b29) b9 b108 (neg2 b51)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b22 : v 22 := u3x2 h.g6.c907 (neg2 b144) (neg2 b85)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b18 : ¬ v 18 := u5x2 (d2375 v h) (neg2 b88) (neg2 b19) (neg2 b104) (neg2 b100)
  have b24 : ¬ v 24 := u4x3 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b22)
  have b17 : ¬ v 17 := u4x0 h.g2.c307 (neg2 b19) (neg2 b45) (neg2 b47)
  have b123 : ¬ v 123 := u3x0 h.g5.c764 (neg2 b77) b18
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b195 : ¬ v 195 := u3x0 h.g9.c1260 (neg2 b54) b24
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d3251 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 179 ∨ v 29 ∨ v 153 ∨ v 31 ∨ ¬ v 60 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 86 ∨ ¬ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b247 : v 247 := u5x1 (d3214 v h) b80 (neg2 b86) (neg2 b51) b29
  exact u11x11 (d3060 v h) b31 b144 (neg2 b247) (neg2 b179) b118 (neg2 b3) (neg2 b6) b153 (neg2 b95) (neg2 b86) (neg2 b60)

theorem d3252 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 91 ∨ ¬ v 16 ∨ v 31 ∨ ¬ v 95 ∨ v 152 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 104 ∨ v 15 ∨ ¬ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b61 : ¬ v 61 := u3x0 h.g4.c470 (neg2 b77) b15
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b80 : v 80 := u11x0 (d3251 v h) (neg2 b179) b29 b153 b31 (neg2 b60) (neg2 b95) (neg2 b51) (neg2 b86) (neg2 b6) (neg2 b3)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b40 : ¬ v 40 := u4x3 h.g2.c282 (neg2 b16) (neg2 b19) (neg2 b37)
  have b17 : ¬ v 17 := u4x1 h.g2.c280 (neg2 b16) (neg2 b37) (neg2 b38)
  have b87 : ¬ v 87 := u3x1 h.g4.c640 (neg2 b104) b40
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  exact u5x5 h.g10.c1405 (neg2 b77) b210 b211 b212 b213

theorem d3253 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 199 ∨ ¬ v 53 ∨ ¬ v 29 ∨ ¬ v 76 ∨ v 9 ∨ ¬ v 16 ∨ v 108 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 104 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b125 : ¬ v 125 := u3x1 h.g8.c1133 (neg2 b178) b9
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b37 : ¬ v 37 := u4x2 h.g2.c282 (neg2 b16) (neg2 b19) (neg2 b40)
  have b251 : ¬ v 251 := u3x0 h.g12.c1803 (neg2 b53) b37
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b170 : v 170 := u2x1 h.g12.c1816 (neg2 b253)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b14 : ¬ v 14 := u4x1 h.g1.c174 (neg2 b3) (neg2 b29) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b35)
  have b173 : ¬ v 173 := u3x0 h.g7.c1085 (neg2 b76) b14
  have b172 : ¬ v 172 := u3x0 h.g7.c1077 (neg2 b51) b13
  exact u3x3 (d2471 v h) (neg2 b170) b173 b172

theorem d3254 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 125 ∨ ¬ v 140 ∨ ¬ v 91 ∨ ¬ v 16 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b214 : ¬ v 214 := u2x0 h.g10.c1444 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b25 : ¬ v 25 := u4x3 h.g1.c159 (neg2 b6) (neg2 b8) (neg2 b24)
  have b22 : ¬ v 22 := u4x2 h.g0.c43 (neg2 b1) (neg2 b2) (neg2 b23)
  have b26 : ¬ v 26 := u4x3 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b23)
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b217 : ¬ v 217 := u3x0 h.g10.c1473 (neg2 b140) b22
  have b216 : ¬ v 216 := u3x0 h.g10.c1470 (neg2 b125) b26
  have b196 : ¬ v 196 := u3x0 h.g9.c1268 (neg2 b125) b26
  have b215 : v 215 := u5x2 h.g10.c1442 (neg2 b78) b214 b216 b217
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : ¬ v 55 := u3x1 h.g10.c1462 (neg2 b215) b25
  exact u2x2 h.g9.c1256 (neg2 b195) b55

theorem d3255 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b104 : v 104 := u5x0 (d3242 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b15 : ¬ v 15 := u5x0 (d3240 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b31 : ¬ v 31 := u8x0 (d3244 v h) (neg2 b95) (neg2 b51) (neg2 b19) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b16 : v 16 := u8x0 (d3245 v h) b143 b108 (neg2 b77) b186 (neg2 b86) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c30 (neg2 b2) (neg2 b16) (neg2 b19)
  have b90 : ¬ v 90 := u8x0 (d3250 v h) (neg2 b95) (neg2 b51) (neg2 b19) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b29 : v 29 := u12x0 (d3252 v h) (neg2 b91) (neg2 b16) b31 (neg2 b95) b152 (neg2 b51) (neg2 b19) (neg2 b104) b15 (neg2 b6) (neg2 b3)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b187 : v 187 := u6x0 (d3063 v h) b188 b193 (neg2 b95) (neg2 b91) (neg2 b51)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b178 : ¬ v 178 := u13x0 (d3253 v h) b199 (neg2 b53) (neg2 b29) (neg2 b76) b9 (neg2 b16) b108 (neg2 b51) (neg2 b19) (neg2 b104) (neg2 b3) (neg2 b1)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b160 : ¬ v 160 := u3x1 h.g8.c1140 (neg2 b179) b9
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b99 : ¬ v 99 := u11x0 (d3254 v h) (neg2 b125) (neg2 b140) (neg2 b91) (neg2 b16) (neg2 b95) (neg2 b51) (neg2 b19) (neg2 b6) (neg2 b2) (neg2 b1)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b197 : ¬ v 197 := u4x2 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b200)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b195 : ¬ v 195 := u3x0 h.g9.c1259 (neg2 b53) b23
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  exact u2x2 h.g9.c1264 (neg2 b196) b120

theorem d3256 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 110 ∨ ¬ v 80 ∨ v 244 ∨ v 196 ∨ v 192 ∨ v 16 ∨ ¬ v 69 ∨ v 25 ∨ v 17 ∨ ¬ v 100 ∨ ¬ v 96 ∨ v 242 ∨ v 222 ∨ v 194 ∨ v 190 ∨ ¬ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b193 : ¬ v 193 := u4x2 h.g13.c2129 (neg2 b96) (neg2 b104) (neg2 b199)
  have b195 : v 195 := u5x3 (d2436 v h) (neg2 b100) (neg2 b199) (neg2 b104) b194
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b241 : v 241 := u7x1 (d2282 v h) (neg2 b110) b193 b16 b17 (neg2 b84) (neg2 b69)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b245 : ¬ v 245 := u10x1 (d2483 v h) (neg2 b80) (neg2 b241) (neg2 b191) b244 b196 (neg2 b96) (neg2 b85) (neg2 b69) b222
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  exact u5x5 h.g11.c1711 (neg2 b85) b242 b243 b244 b245

theorem d3257 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ v 244 ∨ v 196 ∨ v 200 ∨ v 192 ∨ ¬ v 108 ∨ v 16 ∨ v 162 ∨ ¬ v 69 ∨ v 25 ∨ v 17 ∨ v 164 ∨ ¬ v 100 ∨ ¬ v 96 ∨ v 242 ∨ v 222 ∨ v 198 ∨ v 194 ∨ v 190 ∨ ¬ v 104 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b108 : v 108 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b114 : ¬ v 114 := u3x0 h.g5.c709 (neg2 b84) b16
  have b113 : v 113 := u3x2 (d3071 v h) (neg2 b110) b114
  have b199 : ¬ v 199 := u17x0 (d3256 v h) (neg2 b110) (neg2 b80) b244 b196 b192 b16 (neg2 b69) b25 b17 (neg2 b100) (neg2 b96) b242 b222 b194 b190 (neg2 b104)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b81 : v 81 := u2x1 h.g7.c1020 (neg2 b163)
  have b43 : v 43 := u3x2 h.g5.c674 (neg2 b108) (neg2 b81)
  have b44 : v 44 := u3x2 h.g5.c705 (neg2 b113) (neg2 b81)
  exact u4x4 h.g0.c106 (neg2 b1) (neg2 b2) (neg2 b43) (neg2 b44)

theorem d3258 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 16 ∨ v 162 ∨ ¬ v 69 ∨ v 22 ∨ v 25 ∨ v 17 ∨ v 164 ∨ v 29 ∨ ¬ v 100 ∨ ¬ v 96 ∨ v 242 ∨ v 238 ∨ v 222 ∨ v 198 ∨ v 194 ∨ v 190 ∨ v 186 ∨ ¬ v 104 ∨ v 15 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b109 : ¬ v 109 := u3x0 h.g5.c678 (neg2 b84) b15
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b240 : ¬ v 240 := u3x0 h.g11.c1698 (neg2 b105) b15
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b110 : ¬ v 110 := u22x0 (d3257 v h) b244 b196 b200 b192 (neg2 b108) b16 b162 (neg2 b69) b25 b17 b164 (neg2 b100) (neg2 b96) b242 b222 b198 b194 b190 (neg2 b104) (neg2 b2) (neg2 b1)
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b193 : ¬ v 193 := u3x0 h.g9.c1228 (neg2 b145) b16
  have b241 : ¬ v 241 := u3x0 h.g11.c1706 (neg2 b145) b16
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b239 : v 239 := u5x2 h.g11.c1674 (neg2 b84) b238 b240 b241
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  exact u3x3 h.g11.c1693 (neg2 b239) (neg2 b54) b17

theorem d3259 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 90 ∨ v 25 ∨ ¬ v 18 ∨ v 149 ∨ v 29 ∨ ¬ v 100 ∨ v 144 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 86 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b80 : v 80 := u10x8 (d3154 v h) (neg2 b100) b25 (neg2 b18) (neg2 b145) (neg2 b140) (neg2 b86) (neg2 b19) b201 (neg2 b51)
  have b37 : v 37 := u3x2 h.g6.c933 (neg2 b148) (neg2 b80)
  have b36 : v 36 := u3x2 h.g6.c902 (neg2 b143) (neg2 b80)
  exact u4x4 h.g0.c85 (neg2 b1) (neg2 b2) (neg2 b36) (neg2 b37)

theorem d3260 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 80 ∨ v 244 ∨ v 248 ∨ v 25 ∨ v 33 ∨ ¬ v 24 ∨ ¬ v 100 ∨ ¬ v 31 ∨ v 246 ∨ v 242 ∨ v 222 ∨ v 194 ∨ ¬ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b57 : ¬ v 57 := u7x1 (d2792 v h) (neg2 b199) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b195 : v 195 := u5x3 (d2436 v h) (neg2 b100) (neg2 b199) (neg2 b104) b194
  have b247 : ¬ v 247 := u3x0 h.g12.c1769 (neg2 b56) b33
  have b223 : ¬ v 223 := u2x0 h.g11.c1531 b57
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b225 : v 225 := u4x1 (d2472 v h) b223 (neg2 b80) b222
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b165 : v 165 := u2x1 h.g11.c1547 (neg2 b225)
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  exact u5x5 (d2490 v h) (neg2 b165) (neg2 b249) (neg2 b245) (neg2 b31) (neg2 b24)

theorem d3261 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 10 ∨ v 22 ∨ v 29 ∨ ¬ v 96 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 104 ∨ v 15 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b109 : ¬ v 109 := u3x0 h.g5.c678 (neg2 b84) b15
  have b144 : ¬ v 144 := u3x0 h.g6.c906 (neg2 b84) b15
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b238 : ¬ v 238 := u2x0 h.g11.c1676 (neg2 b51)
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b162 : ¬ v 162 := u3x0 h.g7.c1015 (neg2 b69) b10
  have b179 : ¬ v 179 := u13x0 (d3259 v h) (neg2 b90) b25 (neg2 b18) b149 b29 (neg2 b100) b144 (neg2 b51) (neg2 b19) (neg2 b86) (neg2 b2) (neg2 b1)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b16 : v 16 := u22x1 (d3258 v h) (neg2 b105) b162 (neg2 b69) b22 b25 b17 b164 b29 (neg2 b100) (neg2 b96) b242 b238 b222 b198 b194 b190 b186 (neg2 b104) b15 (neg2 b2) (neg2 b1)
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b113 : v 113 := u7x5 (d3098 v h) b23 b25 b196 b244 (neg2 b85) (neg2 b51)
  have b199 : ¬ v 199 := u14x0 (d3260 v h) (neg2 b80) b244 b248 b25 b33 (neg2 b24) (neg2 b100) (neg2 b31) b246 b242 b222 b194 (neg2 b104)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b81 : v 81 := u2x1 h.g7.c1020 (neg2 b163)
  have b43 : v 43 := u3x2 h.g5.c674 (neg2 b108) (neg2 b81)
  have b44 : v 44 := u3x2 h.g5.c705 (neg2 b113) (neg2 b81)
  exact u4x4 h.g0.c106 (neg2 b1) (neg2 b2) (neg2 b43) (neg2 b44)

theorem d3262 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b104 : v 104 := u5x0 (d3242 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b15 : ¬ v 15 := u5x0 (d3240 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b94 : ¬ v 94 := u3x0 h.g4.c542 (neg2 b51) b5
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b95 : ¬ v 95 := u7x0 (d3255 v h) (neg2 b51) (neg2 b19) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b8 : ¬ v 8 := u4x1 h.g1.c180 (neg2 b6) (neg2 b31) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b90 : ¬ v 90 := u11x0 (d3261 v h) b10 b22 b29 (neg2 b96) (neg2 b51) (neg2 b19) (neg2 b104) b15 (neg2 b2) (neg2 b1)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b114 : v 114 := u10x5 (d3234 v h) b208 b129 b4 b169 b149 b8 (neg2 b76) b164 b10
  have b30 : v 30 := u3x2 h.g5.c711 (neg2 b114) (neg2 b86)
  have b23 : v 23 := u3x2 h.g5.c710 (neg2 b114) (neg2 b85)
  exact u4x4 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d3263 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b104 : v 104 := u5x0 (d3242 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b51 : ¬ v 51 := u6x0 (d3262 v h) (neg2 b19) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b95 : ¬ v 95 := u3x0 h.g4.c549 (neg2 b75) b5
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b8 : ¬ v 8 := u4x1 h.g1.c180 (neg2 b6) (neg2 b31) (neg2 b32)
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b114 : v 114 := u10x5 (d3234 v h) b208 b129 b4 b169 b149 b8 (neg2 b76) b164 b10
  have b30 : v 30 := u3x2 h.g5.c711 (neg2 b114) (neg2 b86)
  have b23 : v 23 := u3x2 h.g5.c710 (neg2 b114) (neg2 b85)
  exact u4x4 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d3264 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 51 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : ¬ v 15 := u5x0 (d3240 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b104 : v 104 := u5x0 (d3242 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u5x0 (d3263 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b84 : ¬ v 84 := u3x1 h.g4.c638 (neg2 b104) b19
  have b96 : ¬ v 96 := u2x0 h.g4.c555 b84
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b94 : ¬ v 94 := u3x0 h.g4.c542 (neg2 b51) b5
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b90 : ¬ v 90 := u5x4 (d2322 v h) b29 b108 b143 (neg2 b86)
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b99 : ¬ v 99 := u11x0 (d3243 v h) (neg2 b140) (neg2 b91) b29 (neg2 b31) (neg2 b95) (neg2 b51) (neg2 b86) (neg2 b6) (neg2 b2) (neg2 b1)
  have b87 : v 87 := u7x0 (d3094 v h) b213 b201 (neg2 b77) b128 b19 (neg2 b51)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b33 : ¬ v 33 := u5x3 (d3065 v h) (neg2 b100) (neg2 b40) (neg2 b87) b102
  have b38 : ¬ v 38 := u4x2 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b39)
  have b247 : ¬ v 247 := u6x4 (d3092 v h) b33 b128 b198 b201 (neg2 b86)
  have b80 : ¬ v 80 := u3x1 h.g4.c553 (neg2 b95) b38
  exact u5x5 (d3214 v h) b80 b247 (neg2 b86) (neg2 b51) b29

theorem d3265 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 24 ∨ ¬ v 78 ∨ v 30 ∨ v 187 ∨ v 147 ∨ v 31 ∨ ¬ v 16 ∨ ¬ v 77 ∨ v 152 ∨ v 246 ∨ v 190 ∨ v 186 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b249 : ¬ v 249 := u3x0 h.g12.c1780 (neg2 b145) b30
  have b23 : v 23 := u3x2 h.g6.c931 (neg2 b148) (neg2 b78)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b54 : ¬ v 54 := u3x1 h.g12.c1767 (neg2 b247) b31
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  exact u2x2 h.g8.c1211 (neg2 b191) b54

theorem d3266 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 30 ∨ ¬ v 90 ∨ v 31 ∨ ¬ v 16 ∨ ¬ v 95 ∨ v 152 ∨ v 246 ∨ v 210 ∨ v 198 ∨ v 190 ∨ v 186 ∨ v 177 ∨ v 176 ∨ v 19 ∨ ¬ v 86 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b61 : ¬ v 61 := u3x0 h.g4.c470 (neg2 b77) b15
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b80 : v 80 := u14x0 (d3265 v h) (neg2 b24) (neg2 b78) b30 b187 b147 b31 (neg2 b16) (neg2 b77) b152 b246 b190 b186 (neg2 b86)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b17 : ¬ v 17 := u4x0 h.g2.c285 (neg2 b18) (neg2 b38) (neg2 b39)
  have b37 : ¬ v 37 := u4x2 h.g2.c281 (neg2 b16) (neg2 b18) (neg2 b39)
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  have b148 : ¬ v 148 := u3x0 h.g6.c933 (neg2 b80) b37
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b200 : ¬ v 200 := u3x0 h.g9.c1311 (neg2 b110) b30
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b179 : ¬ v 179 := u4x2 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b188)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b213 : ¬ v 213 := u3x0 h.g10.c1440 (neg2 b160) b19
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  exact u3x3 h.g10.c1429 (neg2 b212) (neg2 b105) b15

theorem d3267 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 90 ∨ ¬ v 51 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b104 : v 104 := u5x0 (d3242 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b15 : ¬ v 15 := u5x0 (d3240 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b19 : ¬ v 19 := u5x0 (d3263 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b84 : ¬ v 84 := u3x1 h.g4.c638 (neg2 b104) b19
  have b96 : ¬ v 96 := u2x0 h.g4.c555 b84
  have b94 : ¬ v 94 := u3x0 h.g4.c542 (neg2 b51) b5
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b16 : v 16 := u8x0 (d3245 v h) b143 b108 (neg2 b77) b186 (neg2 b86) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d3264 v h) (neg2 b51) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b99 : ¬ v 99 := u17x0 (d3266 v h) b30 (neg2 b90) b31 (neg2 b16) (neg2 b95) b152 b246 b210 b198 b190 b186 b177 b176 b19 (neg2 b86) b15
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b10 : ¬ v 10 := u4x1 h.g1.c151 (neg2 b3) (neg2 b22) (neg2 b26)
  have b9 : ¬ v 9 := u4x1 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b26)
  have b88 : ¬ v 88 := u4x0 (d2397 v h) (neg2 b39) (neg2 b40) (neg2 b100)
  have b162 : ¬ v 162 := u3x0 h.g7.c1015 (neg2 b69) b10
  have b125 : ¬ v 125 := u3x1 h.g8.c1133 (neg2 b178) b9
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b191 : ¬ v 191 := u3x0 h.g8.c1216 (neg2 b56) b19
  have b211 : ¬ v 211 := u3x0 h.g10.c1426 (neg2 b56) b19
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b165 : v 165 := u2x1 h.g10.c1435 (neg2 b213)
  have b20 : v 20 := u3x2 h.g9.c1231 (neg2 b193) (neg2 b165)
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b11 : ¬ v 11 := u4x1 h.g0.c31 (neg2 b2) (neg2 b16) (neg2 b20)
  exact u3x3 h.g7.c1045 (neg2 b167) (neg2 b51) b11

theorem d3268 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 51 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b31 : ¬ v 31 := u6x0 (d3264 v h) (neg2 b51) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b104 : v 104 := u5x0 (d3242 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b19 : ¬ v 19 := u5x0 (d3263 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b84 : ¬ v 84 := u3x1 h.g4.c638 (neg2 b104) b19
  have b96 : ¬ v 96 := u2x0 h.g4.c555 b84
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b94 : ¬ v 94 := u3x0 h.g4.c542 (neg2 b51) b5
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b15 : ¬ v 15 := u5x0 (d3240 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b16 : v 16 := u8x0 (d3245 v h) b143 b108 (neg2 b77) b186 (neg2 b86) (neg2 b2) (neg2 b1)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b61 : ¬ v 61 := u3x0 h.g4.c470 (neg2 b77) b15
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b99 : ¬ v 99 := u17x0 (d3266 v h) b30 (neg2 b90) b31 (neg2 b16) (neg2 b95) b152 b246 b210 b198 b190 b186 b177 b176 b19 (neg2 b86) b15
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b178 : ¬ v 178 := u7x0 (d3267 v h) (neg2 b90) (neg2 b51) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b87 : v 87 := u7x0 (d3094 v h) b213 b201 (neg2 b77) b128 b19 (neg2 b51)
  have b36 : ¬ v 36 := u5x4 (d3133 v h) (neg2 b100) (neg2 b87) (neg2 b29) b102
  exact u3x3 h.g6.c909 (neg2 b144) (neg2 b87) b36

theorem d3269 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 91 ∨ v 31 ∨ ¬ v 16 ∨ ¬ v 95 ∨ v 152 ∨ ¬ v 51 ∨ v 19 ∨ ¬ v 86 ∨ v 15 ∨ ¬ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b61 : ¬ v 61 := u3x0 h.g4.c470 (neg2 b77) b15
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b36 : ¬ v 36 := u5x4 (d3067 v h) (neg2 b3) (neg2 b95) (neg2 b91) (neg2 b60)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b80 : v 80 := u11x0 (d3251 v h) (neg2 b179) b29 b153 b31 (neg2 b60) (neg2 b95) (neg2 b51) (neg2 b86) (neg2 b6) (neg2 b3)
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b225 : ¬ v 225 := u3x0 h.g11.c1548 (neg2 b140) b36
  have b253 : ¬ v 253 := u3x0 h.g12.c1817 (neg2 b140) b36
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b87 : v 87 := u7x0 (d3094 v h) b213 b201 (neg2 b77) b128 b19 (neg2 b51)
  have b223 : v 223 := u4x0 (d2472 v h) b225 (neg2 b80) b222
  have b251 : v 251 := u4x0 (d2474 v h) (neg2 b87) b250 b253
  have b17 : ¬ v 17 := u4x1 h.g2.c280 (neg2 b16) (neg2 b37) (neg2 b38)
  have b57 : v 57 := u2x1 h.g11.c1531 (neg2 b223)
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  have b41 : v 41 := u3x2 h.g12.c1807 (neg2 b251) (neg2 b57)
  have b20 : v 20 := u3x2 h.g8.c1217 (neg2 b191) (neg2 b57)
  exact u4x4 h.g2.c283 (neg2 b16) (neg2 b20) (neg2 b37) (neg2 b41)

theorem d3270 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 215 ∨ ¬ v 170 ∨ v 211 ∨ v 22 ∨ ¬ v 23 ∨ ¬ v 78 ∨ ¬ v 16 ∨ ¬ v 77 ∨ v 214 ∨ v 210 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inl z))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b217 : v 217 := u5x4 h.g10.c1442 (neg2 b78) b214 b215 b216
  have b21 : v 21 := u3x2 h.g10.c1441 (neg2 b213) (neg2 b170)
  have b28 : v 28 := u3x2 h.g11.c1478 (neg2 b217) (neg2 b170)
  exact u4x4 h.g2.c242 (neg2 b16) (neg2 b21) (neg2 b23) (neg2 b28)

theorem d3271 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 51 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : ¬ v 15 := u5x0 (d3240 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b104 : v 104 := u5x0 (d3242 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b19 : ¬ v 19 := u5x0 (d3263 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b84 : ¬ v 84 := u3x1 h.g4.c638 (neg2 b104) b19
  have b96 : ¬ v 96 := u2x0 h.g4.c555 b84
  have b94 : ¬ v 94 := u3x0 h.g4.c542 (neg2 b51) b5
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b16 : v 16 := u8x0 (d3245 v h) b143 b108 (neg2 b77) b186 (neg2 b86) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d3264 v h) (neg2 b51) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u6x0 (d3268 v h) (neg2 b51) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b29 : v 29 := u12x0 (d3269 v h) (neg2 b91) b31 (neg2 b16) (neg2 b95) b152 (neg2 b51) b19 (neg2 b86) b15 (neg2 b6) (neg2 b3)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b187 : v 187 := u6x0 (d3063 v h) b188 b193 (neg2 b95) (neg2 b91) (neg2 b51)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b214 : ¬ v 214 := u2x0 h.g10.c1444 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b7 : ¬ v 7 := u4x1 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b18)
  have b17 : ¬ v 17 := u4x2 h.g1.c138 (neg2 b6) (neg2 b8) (neg2 b18)
  have b25 : ¬ v 25 := u4x3 h.g1.c159 (neg2 b6) (neg2 b8) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b29)
  have b22 : ¬ v 22 := u4x2 h.g0.c43 (neg2 b1) (neg2 b2) (neg2 b23)
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b157 : ¬ v 157 := u3x0 h.g7.c983 (neg2 b51) b7
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  have b159 : ¬ v 159 := u3x0 h.g7.c1001 (neg2 b86) b32
  have b124 : ¬ v 124 := u3x0 h.g5.c773 (neg2 b86) b32
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b215 : ¬ v 215 := u3x0 h.g10.c1462 (neg2 b55) b25
  have b105 : ¬ v 105 := u12x0 (d3270 v h) b215 (neg2 b170) b211 b22 (neg2 b23) (neg2 b78) (neg2 b16) (neg2 b77) b214 b210 b15
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b201 : ¬ v 201 := u7x0 (d3058 v h) b192 b31 (neg2 b179) b248 (neg2 b86) (neg2 b51)
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  exact u3x3 h.g10.c1433 (neg2 b212) (neg2 b125) b19

theorem d3272 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b104 : v 104 := u5x0 (d3242 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u5x0 (d3263 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b84 : ¬ v 84 := u3x1 h.g4.c638 (neg2 b104) b19
  have b96 : ¬ v 96 := u2x0 h.g4.c555 b84
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b15 : ¬ v 15 := u5x0 (d3240 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b94 : ¬ v 94 := u3x0 h.g4.c542 (neg2 b51) b5
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b16 : v 16 := u8x0 (d3245 v h) b143 b108 (neg2 b77) b186 (neg2 b86) (neg2 b2) (neg2 b1)
  have b31 : ¬ v 31 := u6x0 (d3264 v h) (neg2 b51) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b90 : ¬ v 90 := u6x0 (d3268 v h) (neg2 b51) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b29 : v 29 := u12x0 (d3269 v h) (neg2 b91) b31 (neg2 b16) (neg2 b95) b152 (neg2 b51) b19 (neg2 b86) b15 (neg2 b6) (neg2 b3)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b187 : v 187 := u6x0 (d3063 v h) b188 b193 (neg2 b95) (neg2 b91) (neg2 b51)
  have b99 : ¬ v 99 := u6x0 (d3271 v h) (neg2 b51) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b7 : ¬ v 7 := u4x1 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b32)
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b157 : ¬ v 157 := u3x0 h.g7.c983 (neg2 b51) b7
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b159 : v 159 := u4x2 (d2468 v h) b158 (neg2 b155) b157
  have b88 : v 88 := u2x1 h.g7.c996 (neg2 b159)
  have b25 : v 25 := u3x2 h.g7.c1000 (neg2 b159) (neg2 b85)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  exact u4x4 h.g3.c373 (neg2 b25) (neg2 b26) (neg2 b46) (neg2 b47)

theorem d3273 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 1 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b15 : ¬ v 15 := u5x0 (d3240 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b104 : v 104 := u5x0 (d3242 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u5x0 (d3263 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b84 : ¬ v 84 := u3x1 h.g4.c638 (neg2 b104) b19
  have b96 : ¬ v 96 := u2x0 h.g4.c555 b84
  have b51 : ¬ v 51 := u5x0 (d3272 v h) (neg2 b6) (neg2 b3) (neg2 b2) (neg2 b1)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : ¬ v 77 := u3x1 h.g4.c470 (neg2 b61) b15
  exact u2x2 h.g4.c548 (neg2 b95) b77

theorem d3274 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 100 ∨ v 15 ∨ v 19 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b103 : ¬ v 103 := u3x0 h.g4.c631 (neg2 b77) b19
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b16 : v 16 := u8x0 (d3245 v h) b143 b108 (neg2 b77) b186 (neg2 b86) (neg2 b2) (neg2 b1)
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b10 : ¬ v 10 := u4x1 h.g1.c151 (neg2 b3) (neg2 b22) (neg2 b26)
  have b9 : ¬ v 9 := u4x1 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b26)
  have b88 : ¬ v 88 := u4x0 (d2397 v h) (neg2 b39) (neg2 b40) (neg2 b100)
  have b162 : ¬ v 162 := u3x0 h.g7.c1015 (neg2 b69) b10
  have b125 : ¬ v 125 := u3x1 h.g8.c1133 (neg2 b178) b9
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b191 : ¬ v 191 := u3x0 h.g8.c1216 (neg2 b56) b19
  have b211 : ¬ v 211 := u3x0 h.g10.c1426 (neg2 b56) b19
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b165 : v 165 := u2x1 h.g10.c1435 (neg2 b213)
  have b20 : v 20 := u3x2 h.g9.c1231 (neg2 b193) (neg2 b165)
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b11 : ¬ v 11 := u4x1 h.g0.c31 (neg2 b2) (neg2 b16) (neg2 b20)
  exact u3x3 h.g7.c1045 (neg2 b167) (neg2 b51) b11

theorem d3275 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 15 ∨ v 19 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u3x0 h.g4.c631 (neg2 b77) b19
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b178 : ¬ v 178 := u9x0 (d3274 v h) (neg2 b100) b15 b19 (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b87 : v 87 := u7x0 (d3094 v h) b213 b201 (neg2 b77) b128 b19 (neg2 b51)
  have b36 : ¬ v 36 := u5x4 (d3133 v h) (neg2 b100) (neg2 b87) (neg2 b29) b102
  exact u3x3 h.g6.c909 (neg2 b144) (neg2 b87) b36

theorem d3277 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 192 ∨ ¬ v 105 ∨ ¬ v 31 ∨ ¬ v 99 ∨ v 30 ∨ ¬ v 29 ∨ ¬ v 86 ∨ ¬ v 95 ∨ ¬ v 51 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b226 : ¬ v 226 := u2x0 h.g11.c1556 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b150 : ¬ v 150 := u3x1 h.g8.c1183 (neg2 b189) b6
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b249 : ¬ v 249 := u3x0 h.g12.c1780 (neg2 b145) b30
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b43 : ¬ v 43 := u4x2 h.g3.c401 (neg2 b29) (neg2 b31) (neg2 b45)
  have b21 : v 21 := u3x2 h.g8.c1218 (neg2 b191) (neg2 b58)
  have b228 : ¬ v 228 := u3x0 h.g11.c1578 (neg2 b105) b43
  have b49 : ¬ v 49 := u4x3 h.g2.c312 (neg2 b18) (neg2 b21) (neg2 b46)
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  exact u3x3 h.g11.c1576 (neg2 b227) (neg2 b58) b49

theorem d3278 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 157 ∨ ¬ v 31 ∨ ¬ v 99 ∨ v 30 ∨ v 15 ∨ v 19 ∨ ¬ v 95 ∨ ¬ v 51 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u3x0 h.g4.c631 (neg2 b77) b19
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b214 : ¬ v 214 := u2x0 h.g10.c1444 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b80 : v 80 := u11x0 (d3277 v h) b192 (neg2 b105) (neg2 b31) (neg2 b99) b30 (neg2 b29) (neg2 b86) (neg2 b95) (neg2 b51) b6
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b33 : ¬ v 33 := u4x1 h.g3.c391 (neg2 b31) (neg2 b38) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g3.c390 (neg2 b31) (neg2 b38) (neg2 b39)
  have b25 : ¬ v 25 := u4x1 h.g3.c348 (neg2 b24) (neg2 b38) (neg2 b39)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b159 : ¬ v 159 := u3x0 h.g7.c1001 (neg2 b86) b32
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b26 : ¬ v 26 := u5x4 (d2251 v h) (neg2 b95) (neg2 b40) (neg2 b80) (neg2 b78)
  have b199 : ¬ v 199 := u3x0 h.g9.c1306 (neg2 b55) b32
  have b215 : ¬ v 215 := u3x0 h.g10.c1462 (neg2 b55) b25
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b217 : v 217 := u5x4 h.g10.c1442 (neg2 b78) b214 b215 b216
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  exact u3x3 h.g11.c1477 (neg2 b217) (neg2 b160) b26

theorem d3279 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 19 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b103 : ¬ v 103 := u3x0 h.g4.c631 (neg2 b77) b19
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b16 : v 16 := u8x0 (d3245 v h) b143 b108 (neg2 b77) b186 (neg2 b86) (neg2 b2) (neg2 b1)
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b100 : ¬ v 100 := u8x0 (d3275 v h) b15 b19 (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b31 : v 31 := u17x3 (d3266 v h) (neg2 b99) b30 (neg2 b90) (neg2 b16) (neg2 b95) b152 b246 b210 b198 b190 b186 b177 b176 b19 (neg2 b86) b15
  have b7 : ¬ v 7 := u4x1 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b18)
  have b157 : ¬ v 157 := u3x0 h.g7.c983 (neg2 b51) b7
  have b105 : ¬ v 105 := u10x0 (d3278 v h) b157 (neg2 b31) (neg2 b99) b30 b15 b19 (neg2 b95) (neg2 b51) b6
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b249 : ¬ v 249 := u3x0 h.g12.c1780 (neg2 b145) b30
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b87 : v 87 := u7x0 (d3094 v h) b213 b201 (neg2 b77) b128 b19 (neg2 b51)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b33 : ¬ v 33 := u4x1 h.g3.c412 (neg2 b31) (neg2 b45) (neg2 b47)
  have b38 : ¬ v 38 := u4x0 h.g3.c433 (neg2 b40) (neg2 b45) (neg2 b47)
  have b247 : ¬ v 247 := u6x4 (d3092 v h) b33 b128 b198 b201 (neg2 b86)
  have b80 : ¬ v 80 := u3x1 h.g4.c553 (neg2 b95) b38
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  exact u2x2 (d3076 v h) (neg2 b135) b138

theorem d3280 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 148 ∨ v 113 ∨ ¬ v 86 ∨ ¬ v 90 ∨ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d3281 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 31 ∨ v 29 ∨ v 16 ∨ ¬ v 15 ∨ ¬ v 104 ∨ v 152 ∨ ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b30 : v 30 := u6x0 (d3280 v h) b148 b113 (neg2 b86) (neg2 b90) b186
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b22 : v 22 := u5x0 (d2651 v h) b29 (neg2 b90) (neg2 b86) (neg2 b78)
  have b17 : ¬ v 17 := u4x1 h.g2.c233 (neg2 b15) (neg2 b22) (neg2 b24)
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b80 : v 80 := u5x0 (d3214 v h) b247 (neg2 b86) (neg2 b51) b29
  have b87 : v 87 := u5x0 (d3213 v h) b211 (neg2 b77) (neg2 b51) b16
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b36 : ¬ v 36 := u4x2 h.g3.c338 (neg2 b22) (neg2 b24) (neg2 b38)
  have b143 : ¬ v 143 := u3x0 h.g6.c902 (neg2 b80) b36
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b33 : v 33 := u3x2 h.g12.c1783 (neg2 b249) (neg2 b160)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b42 : ¬ v 42 := u4x3 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b40)
  have b13 : ¬ v 13 := u4x1 h.g0.c74 (neg2 b2) (neg2 b30) (neg2 b35)
  have b173 : ¬ v 173 := u3x0 h.g7.c1089 (neg2 b80) b42
  have b172 : ¬ v 172 := u3x0 h.g7.c1077 (neg2 b51) b13
  exact u3x3 (d2471 v h) (neg2 b170) b173 b172

theorem d3282 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ v 248 ∨ v 200 ∨ ¬ v 178 ∨ ¬ v 100 ∨ v 31 ∨ v 16 ∨ ¬ v 15 ∨ v 19 ∨ v 152 ∨ ¬ v 77 ∨ ¬ v 51 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : ¬ v 201 := fun z => rejected (Or.inl z)
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inl z))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u3x0 h.g4.c631 (neg2 b77) b19
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b191 : ¬ v 191 := u3x0 h.g8.c1216 (neg2 b56) b19
  have b211 : ¬ v 211 := u3x0 h.g10.c1426 (neg2 b56) b19
  have b17 : v 17 := u7x4 (d3105 v h) b191 b152 b154 (neg2 b77) b119 b190
  have b87 : v 87 := u5x0 (d3213 v h) b211 (neg2 b77) (neg2 b51) b16
  have b5 : ¬ v 5 := u4x1 h.g0.c23 (neg2 b1) (neg2 b15) (neg2 b17)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b115 : ¬ v 115 := u3x1 h.g8.c1131 (neg2 b178) b5
  have b33 : ¬ v 33 := u5x3 (d3065 v h) (neg2 b100) (neg2 b40) (neg2 b87) b102
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b247 : ¬ v 247 := u6x4 (d3092 v h) b33 b128 b198 b201 (neg2 b86)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  exact u3x3 h.g12.c1781 (neg2 b249) (neg2 b150) b31

theorem d3283 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ ¬ v 69 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g7.c1014 (neg2 b162) (neg2 b51)
  have b10 : v 10 := u3x2 h.g7.c1015 (neg2 b162) (neg2 b69)
  exact u4x4 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3) (neg2 b10)

theorem d3284 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 29 ∨ v 16 ∨ ¬ v 15 ∨ ¬ v 104 ∨ v 163 ∨ v 162 ∨ v 152 ∨ ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b31 : v 31 := u11x1 (d3281 v h) (neg2 b78) b29 b16 (neg2 b15) (neg2 b104) b152 (neg2 b90) (neg2 b95) (neg2 b51) (neg2 b2)
  have b22 : v 22 := u5x0 (d2651 v h) b29 (neg2 b90) (neg2 b86) (neg2 b78)
  have b8 : ¬ v 8 := u4x1 h.g1.c129 (neg2 b3) (neg2 b15) (neg2 b18)
  have b80 : v 80 := u9x0 (d3216 v h) (neg2 b60) (neg2 b90) b148 (neg2 b95) (neg2 b104) (neg2 b31) (neg2 b51) b29
  have b25 : ¬ v 25 := u4x3 h.g2.c234 (neg2 b15) (neg2 b18) (neg2 b22)
  have b17 : ¬ v 17 := u4x1 h.g2.c233 (neg2 b15) (neg2 b22) (neg2 b24)
  have b157 : ¬ v 157 := u3x0 h.g7.c984 (neg2 b69) b8
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b123 : ¬ v 123 := u3x0 h.g5.c765 (neg2 b78) b25
  have b36 : ¬ v 36 := u4x2 h.g3.c338 (neg2 b22) (neg2 b24) (neg2 b38)
  have b32 : ¬ v 32 := u4x1 h.g3.c390 (neg2 b31) (neg2 b38) (neg2 b39)
  have b143 : ¬ v 143 := u3x0 h.g6.c902 (neg2 b80) b36
  have b159 : ¬ v 159 := u3x0 h.g7.c1001 (neg2 b86) b32
  have b124 : ¬ v 124 := u3x0 h.g5.c773 (neg2 b86) b32
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b192 : ¬ v 192 := u4x2 h.g13.c2089 (neg2 b95) (neg2 b99) (neg2 b195)
  have b193 : ¬ v 193 := u4x2 h.g13.c2090 (neg2 b95) (neg2 b99) (neg2 b195)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b247 : ¬ v 247 := u3x0 h.g12.c1768 (neg2 b55) b32
  have b199 : ¬ v 199 := u3x0 h.g9.c1306 (neg2 b55) b32
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b164 : v 164 := u4x3 (d2469 v h) (neg2 b160) b162 b163
  have b33 : v 33 := u3x2 h.g12.c1783 (neg2 b249) (neg2 b160)
  have b87 : v 87 := u5x0 (d3213 v h) b211 (neg2 b77) (neg2 b51) b16
  have b40 : v 40 := u3x2 h.g7.c1033 (neg2 b164) (neg2 b87)
  exact u4x4 h.g3.c391 (neg2 b31) (neg2 b33) (neg2 b38) (neg2 b40)

theorem d3285 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 31 ∨ v 201 ∨ ¬ v 100 ∨ v 29 ∨ v 16 ∨ ¬ v 15 ∨ v 19 ∨ v 152 ∨ ¬ v 77 ∨ ¬ v 51 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  exact u13x13 (d3282 v h) b201 b248 b200 (neg2 b178) (neg2 b100) b31 b16 (neg2 b15) b19 b152 (neg2 b77) (neg2 b51) (neg2 b1)

theorem d3286 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ v 201 ∨ ¬ v 100 ∨ v 16 ∨ v 19 ∨ v 147 ∨ ¬ v 77 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u3x0 h.g4.c631 (neg2 b77) b19
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b213 : ¬ v 213 := u3x0 h.g10.c1437 (neg2 b145) b16
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b87 : v 87 := u7x0 (d3094 v h) b213 b201 (neg2 b77) b128 b19 (neg2 b51)
  have b88 : v 88 := u2x1 h.g6.c934 (neg2 b149)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  exact u4x4 (d2397 v h) (neg2 b88) (neg2 b39) (neg2 b40) (neg2 b100)

theorem d3287 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b162 : ¬ v 162 := u5x0 (d3283 v h) (neg2 b69) (neg2 b51) (neg2 b3) (neg2 b1)
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b103 : ¬ v 103 := u3x0 h.g4.c631 (neg2 b77) b19
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b15 : v 15 := u7x0 (d3279 v h) b19 (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b1) (neg2 b2) (neg2 b15)
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b30 : v 30 := u6x0 (d3280 v h) b148 b113 (neg2 b86) (neg2 b90) b186
  have b29 : ¬ v 29 := u4x2 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b30)
  have b99 : ¬ v 99 := u13x0 (d3284 v h) b29 b16 (neg2 b15) (neg2 b104) b163 b162 b152 (neg2 b90) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b145 : ¬ v 145 := u8x0 (d3286 v h) b201 (neg2 b100) b16 b19 b147 (neg2 b77) (neg2 b51)
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b179 : ¬ v 179 := u4x2 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b188)
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b87 : v 87 := u2x1 h.g5.c706 (neg2 b114)
  have b31 : v 31 := u12x1 (d3285 v h) (neg2 b178) b201 (neg2 b100) b29 b16 (neg2 b15) b19 b152 (neg2 b77) (neg2 b51) (neg2 b1)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b80 : v 80 := u9x0 (d3216 v h) (neg2 b60) (neg2 b90) b148 (neg2 b95) (neg2 b104) (neg2 b31) (neg2 b51) b29
  have b38 : ¬ v 38 := u4x2 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b39)
  exact u3x3 h.g4.c553 (neg2 b95) (neg2 b80) b38

theorem d3288 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 30 ∨ ¬ v 16 ∨ ¬ v 104 ∨ v 15 ∨ ¬ v 19 ∨ v 152 ∨ ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b9 : ¬ v 9 := u4x1 h.g0.c30 (neg2 b2) (neg2 b16) (neg2 b19)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b214 : ¬ v 214 := u2x0 h.g10.c1444 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b31 : v 31 := u14x5 (d3247 v h) (neg2 b99) b30 (neg2 b90) b9 (neg2 b16) (neg2 b60) b143 b108 (neg2 b95) b152 (neg2 b51) (neg2 b19) (neg2 b104)
  have b188 : ¬ v 188 := u10x0 (d3246 v h) (neg2 b18) (neg2 b99) b114 (neg2 b90) (neg2 b60) b108 (neg2 b51) (neg2 b19) (neg2 b104)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b7 : ¬ v 7 := u4x1 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b18)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b157 : ¬ v 157 := u3x0 h.g7.c983 (neg2 b51) b7
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b74 : ¬ v 74 := u5x2 (d2324 v h) (neg2 b77) (neg2 b148) (neg2 b104) (neg2 b90)
  have b23 : v 23 := u3x2 h.g6.c931 (neg2 b148) (neg2 b78)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b25 : ¬ v 25 := u4x3 h.g2.c239 (neg2 b16) (neg2 b18) (neg2 b23)
  have b32 : ¬ v 32 := u4x1 h.g3.c411 (neg2 b31) (neg2 b45) (neg2 b46)
  have b47 : ¬ v 47 := u4x3 h.g2.c310 (neg2 b18) (neg2 b19) (neg2 b46)
  have b123 : ¬ v 123 := u3x0 h.g5.c765 (neg2 b78) b25
  have b159 : ¬ v 159 := u3x0 h.g7.c1001 (neg2 b86) b32
  have b124 : ¬ v 124 := u3x0 h.g5.c773 (neg2 b86) b32
  have b88 : ¬ v 88 := u3x1 h.g4.c641 (neg2 b104) b47
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b217 : ¬ v 217 := u2x0 h.g10.c1472 b165
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b215 : ¬ v 215 := u3x0 h.g10.c1462 (neg2 b55) b25
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b216 : v 216 := u5x3 h.g10.c1442 (neg2 b78) b214 b215 b217
  exact u3x3 h.g10.c1466 (neg2 b216) (neg2 b105) b22

theorem d3289 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 45 ∨ ¬ v 81 ∨ v 193 ∨ v 197 ∨ v 201 ∨ v 7 ∨ ¬ v 85 ∨ v 9 ∨ ¬ v 29 ∨ v 108 ∨ v 15 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b120 : ¬ v 120 := u3x1 h.g8.c1132 (neg2 b178) b7
  have b43 : v 43 := u11x1 (d3249 v h) (neg2 b178) (neg2 b81) b197 b201 b7 (neg2 b85) (neg2 b29) b9 b108 (neg2 b51)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b24 : ¬ v 24 := u4x1 h.g3.c359 (neg2 b22) (neg2 b43) (neg2 b45)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  exact u3x3 h.g9.c1260 (neg2 b195) (neg2 b54) b24

theorem d3290 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 157 ∨ v 23 ∨ v 7 ∨ ¬ v 100 ∨ v 30 ∨ v 9 ∨ ¬ v 104 ∨ v 15 ∨ ¬ v 19 ∨ ¬ v 95 ∨ ¬ v 51 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b188 : ¬ v 188 := u20x0 (d3248 v h) b157 b23 (neg2 b32) (neg2 b100) b114 (neg2 b29) (neg2 b90) b119 b154 (neg2 b60) b108 (neg2 b95) b152 b194 b190 b177 b176 (neg2 b19) (neg2 b104)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b150 : ¬ v 150 := u3x1 h.g8.c1183 (neg2 b189) b6
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b197 : ¬ v 197 := u3x0 h.g9.c1273 (neg2 b145) b23
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b178 : ¬ v 178 := u13x0 (d3289 v h) (neg2 b45) (neg2 b81) b193 b197 b201 b7 (neg2 b85) b9 (neg2 b29) b108 b15 (neg2 b51)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b18 : ¬ v 18 := u5x2 (d2375 v h) (neg2 b88) (neg2 b19) (neg2 b104) (neg2 b100)
  have b24 : ¬ v 24 := u4x0 h.g3.c370 (neg2 b26) (neg2 b45) (neg2 b47)
  have b17 : ¬ v 17 := u4x0 h.g2.c307 (neg2 b19) (neg2 b45) (neg2 b47)
  have b123 : ¬ v 123 := u3x0 h.g5.c764 (neg2 b77) b18
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b195 : ¬ v 195 := u3x0 h.g9.c1260 (neg2 b54) b24
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d3291 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 31 ∨ v 23 ∨ v 7 ∨ ¬ v 100 ∨ ¬ v 29 ∨ v 108 ∨ ¬ v 95 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b120 : ¬ v 120 := u3x1 h.g8.c1132 (neg2 b178) b7
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b25 : ¬ v 25 := u4x1 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b38 : ¬ v 38 := u4x2 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b39)
  have b80 : ¬ v 80 := u3x1 h.g4.c553 (neg2 b95) b38
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b244 : v 244 := u7x3 (d3098 v h) b23 b25 b196 (neg2 b85) b113 (neg2 b51)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  exact u2x2 h.g12.c1734 (neg2 b244) b135

theorem d3292 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ v 15 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b19 : v 19 := u6x0 (d3287 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b16 : v 16 := u8x0 (d3245 v h) b143 b108 (neg2 b77) b186 (neg2 b86) (neg2 b2) (neg2 b1)
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b9 : ¬ v 9 := u4x1 h.g0.c30 (neg2 b2) (neg2 b16) (neg2 b19)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b99 : ¬ v 99 := u11x0 (d3288 v h) b30 (neg2 b16) (neg2 b104) b15 (neg2 b19) b152 (neg2 b90) (neg2 b95) (neg2 b51) (neg2 b2)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b7 : ¬ v 7 := u4x1 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b32)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b157 : ¬ v 157 := u3x0 h.g7.c984 (neg2 b69) b8
  have b31 : v 31 := u13x0 (d3290 v h) b157 b23 b7 (neg2 b100) b30 b9 (neg2 b104) b15 (neg2 b19) (neg2 b95) (neg2 b51) b6
  have b178 : ¬ v 178 := u9x0 (d3291 v h) (neg2 b31) b23 b7 (neg2 b100) (neg2 b29) b108 (neg2 b95) (neg2 b51)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b45 : ¬ v 45 := u4x2 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b46)
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  exact u3x3 h.g4.c554 (neg2 b95) (neg2 b81) b45

theorem d3293 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 22 ∨ ¬ v 16 ∨ v 113 ∨ ¬ v 99 ∨ ¬ v 103 ∨ v 15 ∨ ¬ v 19 ∨ v 162 ∨ v 187 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b9 : ¬ v 9 := u4x1 h.g0.c30 (neg2 b2) (neg2 b16) (neg2 b19)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b163 : ¬ v 163 := u3x0 h.g7.c1025 (neg2 b79) b33
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b125 : ¬ v 125 := u3x1 h.g8.c1133 (neg2 b178) b9
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b199 : ¬ v 199 := u11x0 (d3226 v h) b212 (neg2 b87) b192 b196 b216 (neg2 b95) (neg2 b99) (neg2 b103) (neg2 b51) (neg2 b19)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b145 : ¬ v 145 := u3x1 h.g9.c1318 (neg2 b201) b30
  have b164 : v 164 := u4x3 (d2469 v h) (neg2 b160) b162 b163
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b88 : v 88 := u2x1 h.g7.c1027 (neg2 b164)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b43 : v 43 := u3x2 h.g5.c681 (neg2 b109) (neg2 b88)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b44 : ¬ v 44 := u4x3 h.g0.c106 (neg2 b1) (neg2 b2) (neg2 b43)
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  exact u3x3 h.g5.c712 (neg2 b114) (neg2 b88) b44

theorem d3294 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 16 ∨ ¬ v 99 ∨ v 80 ∨ ¬ v 103 ∨ v 15 ∨ ¬ v 19 ∨ v 162 ∨ v 142 ∨ ¬ v 60 ∨ ¬ v 69 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c30 (neg2 b2) (neg2 b16) (neg2 b19)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b178 : ¬ v 178 := u14x0 (d3293 v h) b22 (neg2 b16) b113 (neg2 b99) (neg2 b103) b15 (neg2 b19) b162 b187 (neg2 b95) (neg2 b51) (neg2 b2) (neg2 b1)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b160 : ¬ v 160 := u3x1 h.g8.c1140 (neg2 b179) b9
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b217 : ¬ v 217 := u3x0 h.g10.c1473 (neg2 b140) b22
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b87 : v 87 := u6x4 (d3079 v h) (neg2 b69) b197 (neg2 b78) b25 b217
  have b36 : ¬ v 36 := u5x4 (d3196 v h) (neg2 b19) b201 b80 (neg2 b60)
  exact u3x3 h.g6.c909 (neg2 b144) (neg2 b87) b36

theorem d3295 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 87 ∨ v 196 ∨ v 220 ∨ v 192 ∨ v 212 ∨ ¬ v 178 ∨ v 23 ∨ v 104 ∨ ¬ v 19 ∨ v 187 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b218 : ¬ v 218 := u2x0 h.g11.c1481 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b216 : v 216 := u11x5 (d3226 v h) (neg2 b199) b212 (neg2 b87) b192 b196 (neg2 b95) (neg2 b99) (neg2 b103) (neg2 b51) (neg2 b19)
  have b219 : ¬ v 219 := u3x0 h.g11.c1500 (neg2 b56) b33
  have b130 : v 130 := u2x1 h.g10.c1465 (neg2 b216)
  have b110 : ¬ v 110 := u3x1 h.g10.c1467 (neg2 b216) b23
  have b221 : v 221 := u5x4 h.g11.c1479 (neg2 b79) b218 b219 b220
  have b11 : v 11 := u3x2 h.g8.c1134 (neg2 b178) (neg2 b130)
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b165 : v 165 := u2x1 h.g11.c1509 (neg2 b221)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  exact u3x3 h.g8.c1186 (neg2 b189) (neg2 b165) b12

theorem d3296 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 16 ∨ v 15 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b104 : ¬ v 104 := u7x0 (d3292 v h) b15 (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b162 : ¬ v 162 := u5x0 (d3283 v h) (neg2 b69) (neg2 b51) (neg2 b3) (neg2 b1)
  have b19 : v 19 := u6x0 (d3287 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b80 : ¬ v 80 := u3x1 (d3036 v h) b104 (neg2 b95)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b22 : v 22 := u15x0 (d3294 v h) (neg2 b16) (neg2 b99) b80 (neg2 b103) b15 (neg2 b19) b162 b142 (neg2 b60) (neg2 b69) (neg2 b95) (neg2 b51) (neg2 b2) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g1.c151 (neg2 b3) (neg2 b22) (neg2 b26)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b29 : ¬ v 29 := u4x2 h.g2.c317 (neg2 b22) (neg2 b24) (neg2 b31)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b7 : ¬ v 7 := u4x1 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b18)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b163 : ¬ v 163 := u3x0 h.g7.c1025 (neg2 b79) b33
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b120 : ¬ v 120 := u3x1 h.g8.c1132 (neg2 b178) b7
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b220 : ¬ v 220 := u3x0 h.g11.c1503 (neg2 b105) b29
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b199 : ¬ v 199 := u15x0 (d3295 v h) (neg2 b87) b196 b220 b192 b212 (neg2 b178) b23 b104 (neg2 b19) b187 (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b1)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b164 : v 164 := u4x3 (d2469 v h) (neg2 b160) b162 b163
  have b189 : ¬ v 189 := u3x0 h.g8.c1185 (neg2 b160) b10
  have b88 : v 88 := u2x1 h.g7.c1027 (neg2 b164)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b43 : v 43 := u3x2 h.g5.c681 (neg2 b109) (neg2 b88)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b44 : ¬ v 44 := u4x3 h.g0.c106 (neg2 b1) (neg2 b2) (neg2 b43)
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  exact u3x3 h.g5.c712 (neg2 b114) (neg2 b88) b44

theorem d3297 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 15 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b104 : ¬ v 104 := u7x0 (d3292 v h) b15 (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b19 : v 19 := u6x0 (d3287 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b80 : ¬ v 80 := u3x1 (d3036 v h) b104 (neg2 b95)
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b162 : ¬ v 162 := u5x0 (d3283 v h) (neg2 b69) (neg2 b51) (neg2 b3) (neg2 b1)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b7 : ¬ v 7 := u4x1 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b18)
  have b22 : v 22 := u15x0 (d3294 v h) (neg2 b16) (neg2 b99) b80 (neg2 b103) b15 (neg2 b19) b162 b142 (neg2 b60) (neg2 b69) (neg2 b95) (neg2 b51) (neg2 b2) (neg2 b1)
  have b29 : ¬ v 29 := u4x2 h.g2.c317 (neg2 b22) (neg2 b24) (neg2 b31)
  have b178 : ¬ v 178 := u8x0 (d3296 v h) (neg2 b16) b15 (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b155 : ¬ v 155 := u3x1 h.g8.c1139 (neg2 b179) b7
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b36 : ¬ v 36 := u5x4 (d3196 v h) (neg2 b19) b201 b80 (neg2 b60)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b87 : ¬ v 87 := u3x1 h.g6.c909 (neg2 b144) b36
  have b217 : ¬ v 217 := u3x0 h.g10.c1474 (neg2 b145) b23
  exact u6x6 (d3079 v h) (neg2 b69) b197 (neg2 b78) b25 b87 b217

theorem d3298 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 192 ∨ v 212 ∨ v 30 ∨ v 16 ∨ v 17 ∨ ¬ v 103 ∨ v 187 ∨ ¬ v 95 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b193 : ¬ v 193 := u4x2 h.g13.c2121 (neg2 b95) (neg2 b103) (neg2 b200)
  have b110 : ¬ v 110 := u3x1 h.g9.c1311 (neg2 b200) b30
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  exact u3x3 h.g10.c1437 (neg2 b213) (neg2 b145) b16

theorem d3299 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 29 ∨ v 16 ∨ ¬ v 99 ∨ ¬ v 103 ∨ v 15 ∨ ¬ v 19 ∨ v 162 ∨ v 187 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b163 : ¬ v 163 := u3x0 h.g7.c1025 (neg2 b79) b33
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b199 : ¬ v 199 := u11x0 (d3226 v h) b212 (neg2 b87) b192 b196 b216 (neg2 b95) (neg2 b99) (neg2 b103) (neg2 b51) (neg2 b19)
  have b200 : ¬ v 200 := u10x0 (d3298 v h) b192 b212 b30 b16 b17 (neg2 b103) b187 (neg2 b95) (neg2 b51)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b110 : ¬ v 110 := u16x0 (d3227 v h) b192 b196 b216 b200 (neg2 b109) b163 (neg2 b95) (neg2 b99) (neg2 b103) b162 (neg2 b51) (neg2 b19) b16 (neg2 b2) (neg2 b1)
  have b145 : ¬ v 145 := u3x1 h.g9.c1318 (neg2 b201) b30
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d3300 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 16 ∨ ¬ v 99 ∨ v 80 ∨ ¬ v 103 ∨ v 15 ∨ ¬ v 19 ∨ v 162 ∨ ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b105 : ¬ v 105 := u13x0 (d3299 v h) (neg2 b29) b16 (neg2 b99) (neg2 b103) b15 (neg2 b19) b162 b187 (neg2 b95) (neg2 b51) (neg2 b2) (neg2 b1)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b217 : ¬ v 217 := u3x0 h.g10.c1473 (neg2 b140) b22
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b87 : v 87 := u6x4 (d3079 v h) (neg2 b69) b197 (neg2 b78) b25 b217
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b36 : v 36 := u3x2 h.g6.c909 (neg2 b144) (neg2 b87)
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  exact u5x5 (d3196 v h) (neg2 b19) b201 b80 (neg2 b60) (neg2 b36)

theorem d3301 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 87 ∨ v 220 ∨ v 192 ∨ v 212 ∨ ¬ v 178 ∨ v 104 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b19 : v 19 := u6x0 (d3287 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b196 : ¬ v 196 := u4x2 h.g14.c2149 (neg2 b99) (neg2 b103) (neg2 b199)
  have b216 : v 216 := u11x5 (d3226 v h) (neg2 b199) b212 (neg2 b87) b192 b196 (neg2 b95) (neg2 b99) (neg2 b103) (neg2 b51) (neg2 b19)
  have b23 : v 23 := u15x7 (d3295 v h) (neg2 b199) (neg2 b87) b196 b220 b192 b212 (neg2 b178) b104 (neg2 b19) b187 (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b1)
  have b22 : v 22 := u3x2 h.g10.c1466 (neg2 b216) (neg2 b105)
  exact u4x4 h.g0.c43 (neg2 b1) (neg2 b2) (neg2 b22) (neg2 b23)

theorem d3302 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 15 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b162 : ¬ v 162 := u5x0 (d3283 v h) (neg2 b69) (neg2 b51) (neg2 b3) (neg2 b1)
  have b19 : v 19 := u6x0 (d3287 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b104 : ¬ v 104 := u7x0 (d3292 v h) b15 (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b80 : ¬ v 80 := u3x1 (d3036 v h) b104 (neg2 b95)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b16 : ¬ v 16 := u7x0 (d3297 v h) b15 (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b29 : ¬ v 29 := u13x0 (d3300 v h) b16 (neg2 b99) b80 (neg2 b103) b15 (neg2 b19) b162 (neg2 b90) (neg2 b95) (neg2 b51) (neg2 b2) (neg2 b1)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b153 : ¬ v 153 := u3x0 h.g6.c961 (neg2 b77) b17
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b163 : ¬ v 163 := u3x0 h.g7.c1025 (neg2 b79) b33
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b135 : ¬ v 135 := u2x1 (d2711 v h) b104
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b218 : ¬ v 218 := u2x0 h.g11.c1481 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b220 : ¬ v 220 := u3x0 h.g11.c1503 (neg2 b105) b29
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b199 : ¬ v 199 := u12x0 (d3301 v h) (neg2 b87) b220 b192 b212 (neg2 b178) b104 (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b164 : v 164 := u4x3 (d2469 v h) (neg2 b160) b162 b163
  have b221 : ¬ v 221 := u3x0 h.g11.c1514 (neg2 b160) b33
  have b88 : v 88 := u2x1 h.g7.c1027 (neg2 b164)
  have b40 : v 40 := u3x2 h.g7.c1033 (neg2 b164) (neg2 b87)
  have b219 : v 219 := u5x2 h.g11.c1479 (neg2 b79) b218 b220 b221
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b38 : ¬ v 38 := u4x2 h.g3.c349 (neg2 b24) (neg2 b26) (neg2 b40)
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b154 : ¬ v 154 := u3x0 h.g7.c971 (neg2 b87) b38
  have b35 : v 35 := u3x2 h.g11.c1501 (neg2 b219) (neg2 b58)
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b21 : ¬ v 21 := u4x1 h.g2.c270 (neg2 b18) (neg2 b32) (neg2 b35)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b191 : ¬ v 191 := u3x0 h.g8.c1218 (neg2 b58) b21
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d3303 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : v 19 := u6x0 (d3287 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b162 : ¬ v 162 := u5x0 (d3283 v h) (neg2 b69) (neg2 b51) (neg2 b3) (neg2 b1)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b104 : ¬ v 104 := u7x0 (d3292 v h) b15 (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b80 : ¬ v 80 := u3x1 (d3036 v h) b104 (neg2 b95)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b16 : ¬ v 16 := u7x0 (d3297 v h) b15 (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b29 : ¬ v 29 := u13x0 (d3300 v h) b16 (neg2 b99) b80 (neg2 b103) b15 (neg2 b19) b162 (neg2 b90) (neg2 b95) (neg2 b51) (neg2 b2) (neg2 b1)
  have b178 : ¬ v 178 := u7x0 (d3302 v h) b15 (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b22 : v 22 := u11x2 (d3241 v h) (neg2 b140) b25 b143 b142 (neg2 b69) b29 b80 (neg2 b78) (neg2 b60) (neg2 b19)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b36 : ¬ v 36 := u5x4 (d3196 v h) (neg2 b19) b201 b80 (neg2 b60)
  have b23 : ¬ v 23 := u4x3 h.g0.c43 (neg2 b1) (neg2 b2) (neg2 b22)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b87 : ¬ v 87 := u3x1 h.g6.c909 (neg2 b144) b36
  have b217 : ¬ v 217 := u3x0 h.g10.c1474 (neg2 b145) b23
  have b197 : ¬ v 197 := u3x0 h.g9.c1273 (neg2 b145) b23
  exact u6x6 (d3079 v h) (neg2 b69) b197 (neg2 b78) b25 b87 b217

theorem d3304 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 15 ∨ ¬ v 90 ∨ ¬ v 77 ∨ ¬ v 51 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b1) (neg2 b2) (neg2 b15)
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b86 : ¬ v 86 := u6x3 (d3280 v h) b30 b148 b113 (neg2 b90) b186
  have b104 : ¬ v 104 := u2x0 h.g4.c635 b86
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  exact u4x4 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b29) (neg2 b32)

theorem d3305 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 80 ∨ ¬ v 104 ∨ v 29 ∨ v 16 ∨ ¬ v 15 ∨ ¬ v 19 ∨ v 162 ∨ v 152 ∨ ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b163 : v 163 := u13x5 (d3284 v h) (neg2 b99) b29 b16 (neg2 b15) (neg2 b104) b162 b152 (neg2 b90) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b40 : v 40 := u3x2 h.g7.c1026 (neg2 b163) (neg2 b80)
  exact u4x4 h.g2.c289 (neg2 b18) (neg2 b19) (neg2 b39) (neg2 b40)

theorem d3306 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 55 ∨ ¬ v 100 ∨ ¬ v 38 ∨ ¬ v 104 ∨ ¬ v 19 ∨ v 152 ∨ ¬ v 95 ∨ v 190 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b119 : ¬ v 119 := u5x0 (d2388 v h) (neg2 b85) (neg2 b38) (neg2 b26) (neg2 b104)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b24 : ¬ v 24 := u4x0 h.g3.c349 (neg2 b26) (neg2 b38) (neg2 b40)
  have b17 : ¬ v 17 := u4x0 h.g2.c286 (neg2 b19) (neg2 b38) (neg2 b40)
  have b18 : ¬ v 18 := u4x0 h.g2.c289 (neg2 b19) (neg2 b39) (neg2 b40)
  have b154 : ¬ v 154 := u3x1 (d2370 v h) b24 (neg2 b95)
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  exact u3x3 h.g8.c1215 (neg2 b191) (neg2 b55) b18

theorem d3307 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 196 ∨ v 244 ∨ ¬ v 100 ∨ ¬ v 38 ∨ ¬ v 30 ∨ ¬ v 104 ∨ v 16 ∨ ¬ v 19 ∨ v 152 ∨ ¬ v 95 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b195 : v 195 := u5x3 (d2436 v h) (neg2 b100) (neg2 b199) (neg2 b104) b194
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b87 : ¬ v 87 := u9x0 (d3306 v h) (neg2 b55) (neg2 b100) (neg2 b38) (neg2 b104) (neg2 b19) b152 (neg2 b95) b190
  have b211 : v 211 := u5x1 (d3213 v h) b87 (neg2 b77) (neg2 b51) b16
  have b57 : v 57 := u2x1 h.g10.c1420 (neg2 b211)
  have b18 : v 18 := u3x2 h.g10.c1425 (neg2 b211) (neg2 b55)
  have b34 : v 34 := u3x2 h.g9.c1307 (neg2 b199) (neg2 b57)
  have b27 : v 27 := u3x2 h.g9.c1262 (neg2 b195) (neg2 b57)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b23 : ¬ v 23 := u4x0 h.g2.c325 (neg2 b27) (neg2 b30) (neg2 b34)
  exact u7x7 (d3098 v h) b23 b25 b196 b244 (neg2 b85) b113 (neg2 b51)

theorem d3308 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 104 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b15 : v 15 := u6x0 (d3303 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b29 : ¬ v 29 := u7x0 (d3304 v h) (neg2 b15) (neg2 b90) (neg2 b77) (neg2 b51) (neg2 b2) (neg2 b1)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b1) (neg2 b2) (neg2 b15)
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b113 : ¬ v 113 := u3x0 h.g5.c702 (neg2 b77) b16
  have b30 : v 30 := u6x0 (d3280 v h) b148 b113 (neg2 b86) (neg2 b90) b186
  have b19 : v 19 := u6x0 (d3287 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g1.c130 (neg2 b3) (neg2 b15) (neg2 b19)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b162 : ¬ v 162 := u5x0 (d3283 v h) (neg2 b69) (neg2 b51) (neg2 b3) (neg2 b1)
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b99 : ¬ v 99 := u14x0 (d3305 v h) (neg2 b80) (neg2 b104) b29 b16 (neg2 b15) (neg2 b19) b162 b152 (neg2 b90) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b119 : ¬ v 119 := u5x0 (d2388 v h) (neg2 b85) (neg2 b38) (neg2 b26) (neg2 b104)
  have b22 : ¬ v 22 := u4x2 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b26)
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b199 : ¬ v 199 := u12x0 (d3307 v h) b196 b244 (neg2 b100) (neg2 b38) (neg2 b30) (neg2 b104) b16 (neg2 b19) b152 (neg2 b95) (neg2 b51)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b189 : ¬ v 189 := u3x0 h.g8.c1185 (neg2 b160) b10
  have b81 : v 81 := u2x1 h.g7.c1020 (neg2 b163)
  have b40 : v 40 := u3x2 h.g7.c1026 (neg2 b163) (neg2 b80)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b43 : v 43 := u3x2 h.g5.c674 (neg2 b108) (neg2 b81)
  have b24 : ¬ v 24 := u4x0 h.g3.c349 (neg2 b26) (neg2 b38) (neg2 b40)
  have b17 : ¬ v 17 := u4x0 h.g2.c286 (neg2 b19) (neg2 b38) (neg2 b40)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b47 : ¬ v 47 := u4x3 h.g3.c433 (neg2 b38) (neg2 b40) (neg2 b45)
  have b44 : ¬ v 44 := u4x3 h.g0.c106 (neg2 b1) (neg2 b2) (neg2 b43)
  have b154 : ¬ v 154 := u3x1 (d2370 v h) b24 (neg2 b95)
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  have b212 : ¬ v 212 := u3x0 h.g10.c1430 (neg2 b110) b16
  have b88 : ¬ v 88 := u3x1 h.g4.c641 (neg2 b104) b47
  have b74 : ¬ v 74 := u3x1 h.g4.c507 (neg2 b90) b44
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  exact u2x2 h.g10.c1435 (neg2 b213) b165

theorem d3309 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 47 ∨ ¬ v 81 ∨ ¬ v 19 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b46 : v 46 := u3x2 h.g4.c594 (neg2 b99) (neg2 b81)
  exact u4x4 h.g2.c310 (neg2 b18) (neg2 b19) (neg2 b46) (neg2 b47)

theorem d3310 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b15 : v 15 := u6x0 (d3303 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b29 : ¬ v 29 := u7x0 (d3304 v h) (neg2 b15) (neg2 b90) (neg2 b77) (neg2 b51) (neg2 b2) (neg2 b1)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b1) (neg2 b2) (neg2 b15)
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b19 : v 19 := u6x0 (d3287 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b105 : ¬ v 105 := u7x0 (d3308 v h) (neg2 b104) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b88 : v 88 := u2x1 h.g6.c934 (neg2 b149)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b17 : ¬ v 17 := u4x0 h.g2.c307 (neg2 b19) (neg2 b45) (neg2 b47)
  have b99 : ¬ v 99 := u5x0 (d3309 v h) (neg2 b47) (neg2 b81) (neg2 b19) (neg2 b77)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : ¬ v 18 := u5x2 (d2375 v h) (neg2 b88) (neg2 b19) (neg2 b104) (neg2 b100)
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b123 : ¬ v 123 := u3x0 h.g5.c764 (neg2 b77) b18
  have b31 : ¬ v 31 := u4x0 h.g3.c411 (neg2 b32) (neg2 b45) (neg2 b46)
  have b22 : ¬ v 22 := u4x2 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b26)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : ¬ v 55 := u3x1 h.g8.c1215 (neg2 b191) b18
  exact u2x2 h.g9.c1256 (neg2 b195) b55

theorem d3311 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b104 : ¬ v 104 := u6x0 (d3310 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b80 : ¬ v 80 := u3x1 (d3036 v h) b104 (neg2 b95)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b19 : v 19 := u6x0 (d3287 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b15 : v 15 := u6x0 (d3303 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b29 : ¬ v 29 := u7x0 (d3304 v h) (neg2 b15) (neg2 b90) (neg2 b77) (neg2 b51) (neg2 b2) (neg2 b1)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b143 : ¬ v 143 := u3x0 h.g6.c901 (neg2 b79) b29
  have b22 : ¬ v 22 := u4x2 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b26)
  have b140 : ¬ v 140 := u11x0 (d3241 v h) b25 b22 b143 b142 (neg2 b69) b29 b80 (neg2 b78) (neg2 b60) (neg2 b19)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b220 : ¬ v 220 := u3x0 h.g11.c1503 (neg2 b105) b29
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b163 : ¬ v 163 := u3x0 h.g7.c1025 (neg2 b79) b33
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b1) (neg2 b2) (neg2 b15)
  have b162 : ¬ v 162 := u5x0 (d3283 v h) (neg2 b69) (neg2 b51) (neg2 b3) (neg2 b1)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b218 : ¬ v 218 := u2x0 h.g11.c1481 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b192 : ¬ v 192 := u4x2 h.g13.c2119 (neg2 b95) (neg2 b103) (neg2 b199)
  have b212 : v 212 := u11x1 (d3226 v h) (neg2 b199) (neg2 b87) b192 b196 b216 (neg2 b95) (neg2 b99) (neg2 b103) (neg2 b51) (neg2 b19)
  have b219 : ¬ v 219 := u3x0 h.g11.c1500 (neg2 b56) b33
  have b110 : ¬ v 110 := u16x0 (d3227 v h) b192 b196 b216 b200 (neg2 b109) b163 (neg2 b95) (neg2 b99) (neg2 b103) b162 (neg2 b51) (neg2 b19) b16 (neg2 b2) (neg2 b1)
  have b130 : v 130 := u2x1 h.g10.c1428 (neg2 b212)
  have b221 : v 221 := u5x4 h.g11.c1479 (neg2 b79) b218 b219 b220
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b11 : v 11 := u3x2 h.g8.c1134 (neg2 b178) (neg2 b130)
  have b165 : v 165 := u2x1 h.g11.c1509 (neg2 b221)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  exact u3x3 h.g8.c1186 (neg2 b189) (neg2 b165) b12

theorem d3312 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b76 : ¬ v 76 := u3x1 h.g4.c550 (neg2 b95) b6
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b162 : ¬ v 162 := u5x0 (d3283 v h) (neg2 b69) (neg2 b51) (neg2 b3) (neg2 b1)
  have b19 : v 19 := u6x0 (d3287 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b15 : v 15 := u6x0 (d3303 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b1) (neg2 b2) (neg2 b15)
  have b10 : ¬ v 10 := u4x1 h.g1.c130 (neg2 b3) (neg2 b15) (neg2 b19)
  have b29 : ¬ v 29 := u7x0 (d3304 v h) (neg2 b15) (neg2 b90) (neg2 b77) (neg2 b51) (neg2 b2) (neg2 b1)
  have b104 : ¬ v 104 := u6x0 (d3310 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b100 : ¬ v 100 := u2x0 (d2877 v h) b104
  have b103 : v 103 := u3x0 (d2457 v h) b104 b102
  have b80 : ¬ v 80 := u3x1 (d3036 v h) b104 (neg2 b95)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b143 : ¬ v 143 := u3x0 h.g6.c901 (neg2 b79) b29
  have b22 : ¬ v 22 := u4x2 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b140 : ¬ v 140 := u11x0 (d3241 v h) b25 b22 b143 b142 (neg2 b69) b29 b80 (neg2 b78) (neg2 b60) (neg2 b19)
  have b163 : ¬ v 163 := u3x0 h.g7.c1025 (neg2 b79) b33
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b216 : ¬ v 216 := u3x0 h.g10.c1466 (neg2 b105) b22
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b199 : ¬ v 199 := u6x0 (d3311 v h) (neg2 b95) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b189 : ¬ v 189 := u3x0 h.g8.c1185 (neg2 b160) b10
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b192 : ¬ v 192 := u3x0 h.g8.c1221 (neg2 b110) b16
  exact u16x16 (d3227 v h) (neg2 b110) b192 b196 b216 b200 (neg2 b109) b163 (neg2 b95) (neg2 b99) (neg2 b103) b162 (neg2 b51) (neg2 b19) b16 (neg2 b2) (neg2 b1)

theorem d3313 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr z)
  have b91 : ¬ v 91 := u2x0 h.g13.c1995 (neg2 b94)
  have b69 : ¬ v 69 := u3x1 h.g4.c543 (neg2 b94) b6
  have b90 : v 90 := u2x0 (d2454 v h) b91
  exact u2x2 h.g4.c500 (neg2 b90) b69

theorem d3314 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 76 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b95 : ¬ v 95 := u5x0 (d3312 v h) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b94 : ¬ v 94 := u2x0 (d3313 v h) b6
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b153 : ¬ v 153 := u3x0 h.g6.c960 (neg2 b76) b6
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b193 : ¬ v 193 := u7x0 (d3148 v h) b158 b153 b159 (neg2 b31) (neg2 b96) (neg2 b51)
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b187 : ¬ v 187 := u3x0 h.g8.c1169 (neg2 b54) b6
  have b207 : ¬ v 207 := u3x0 h.g10.c1387 (neg2 b54) b6
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  exact u3x3 h.g10.c1400 (neg2 b209) (neg2 b145) b4

theorem d3315 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 29 ∨ v 192 ∨ ¬ v 76 ∨ ¬ v 96 ∨ ¬ v 51 ∨ v 4 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b9 : ¬ v 9 := u4x1 h.g0.c30 (neg2 b2) (neg2 b16) (neg2 b19)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b162 : ¬ v 162 := u3x0 h.g7.c1014 (neg2 b51) b9
  have b114 : ¬ v 114 := u3x0 h.g5.c710 (neg2 b85) b23
  have b201 : ¬ v 201 := u7x0 (d3140 v h) b113 b30 b29 b33 (neg2 b86) (neg2 b51)
  have b199 : ¬ v 199 := u10x0 (d3141 v h) b4 b30 b208 (neg2 b24) (neg2 b100) (neg2 b31) (neg2 b104) (neg2 b76) (neg2 b51)
  have b10 : v 10 := u11x9 (d3224 v h) (neg2 b76) b208 b129 b164 b114 b162 b206 b198 b186 b4
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b8 : ¬ v 8 := u4x0 h.g1.c142 (neg2 b10) (neg2 b18) (neg2 b19)
  have b14 : ¬ v 14 := u8x1 (d3139 v h) (neg2 b200) b192 b29 (neg2 b96) (neg2 b104) (neg2 b76) (neg2 b51)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b138 : ¬ v 138 := u3x0 h.g6.c857 (neg2 b76) b14
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  exact u7x7 (d3098 v h) b23 b25 b196 b244 (neg2 b85) b113 (neg2 b51)

theorem d3317 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 188 ∨ ¬ v 76 ∨ v 208 ∨ v 206 ∨ v 186 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b187 : ¬ v 187 := u3x0 h.g8.c1169 (neg2 b54) b6
  have b207 : ¬ v 207 := u3x0 h.g10.c1387 (neg2 b54) b6
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  exact u3x3 h.g10.c1400 (neg2 b209) (neg2 b145) b4

theorem d3318 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b95 : ¬ v 95 := u5x0 (d3312 v h) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b94 : ¬ v 94 := u2x0 (d3313 v h) b6
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b226 : ¬ v 226 := u2x0 h.g11.c1556 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b153 : ¬ v 153 := u3x0 h.g6.c960 (neg2 b76) b6
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b29 : ¬ v 29 := u6x0 (d3314 v h) (neg2 b76) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b16 : ¬ v 16 := u8x0 (d3315 v h) b29 b192 (neg2 b76) (neg2 b96) (neg2 b51) b4 (neg2 b2)
  have b114 : ¬ v 114 := u3x0 h.g5.c709 (neg2 b84) b16
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b54 : ¬ v 54 := u8x0 (d3317 v h) b188 (neg2 b76) b208 b206 b186 b6 b4
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b74 : v 74 := u9x8 (d2181 v h) (neg2 b193) b164 (neg2 b24) (neg2 b26) (neg2 b104) (neg2 b96) b198 (neg2 b76)
  have b158 : v 158 := u7x1 (d3148 v h) (neg2 b193) b153 b159 (neg2 b31) (neg2 b96) (neg2 b51)
  have b227 : ¬ v 227 := u2x0 h.g11.c1570 (neg2 b74)
  have b81 : v 81 := u2x1 h.g7.c989 (neg2 b158)
  exact u4x4 (d2473 v h) b227 b228 b226 (neg2 b81)

theorem d3319 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 201 ∨ ¬ v 104 ∨ ¬ v 96 ∨ v 198 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b199 : ¬ v 199 := u4x3 h.g13.c2129 (neg2 b96) (neg2 b104) (neg2 b193)
  have b200 : ¬ v 200 := u4x3 h.g13.c2130 (neg2 b96) (neg2 b104) (neg2 b193)
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d3320 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 29 ∨ ¬ v 90 ∨ ¬ v 96 ∨ ¬ v 51 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : ¬ v 201 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b193 : ¬ v 193 := u5x0 (d3319 v h) b201 (neg2 b104) (neg2 b96) b198
  have b178 : ¬ v 178 := u8x0 (d2485 v h) b193 (neg2 b96) (neg2 b85) (neg2 b69) (neg2 b31) (neg2 b29) (neg2 b51)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b143 : v 143 := u4x1 (d2465 v h) (neg2 b140) b144 b142
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b80 : v 80 := u10x8 (d3154 v h) (neg2 b100) b25 (neg2 b18) (neg2 b145) (neg2 b140) (neg2 b86) (neg2 b19) b201 (neg2 b51)
  have b37 : v 37 := u3x2 h.g6.c933 (neg2 b148) (neg2 b80)
  have b36 : v 36 := u3x2 h.g6.c902 (neg2 b143) (neg2 b80)
  exact u4x4 h.g0.c85 (neg2 b1) (neg2 b2) (neg2 b36) (neg2 b37)

theorem d3321 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 162 ∨ ¬ v 90 ∨ ¬ v 96 ∨ ¬ v 51 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b226 : ¬ v 226 := u2x0 h.g11.c1556 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b22 : ¬ v 22 := u5x2 (d2692 v h) (neg2 b96) (neg2 b29) (neg2 b86) (neg2 b85)
  have b201 : v 201 := u7x0 (d3320 v h) (neg2 b29) (neg2 b90) (neg2 b96) (neg2 b51) (neg2 b2) (neg2 b1)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b145 : ¬ v 145 := u3x1 h.g9.c1318 (neg2 b201) b30
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b81 : v 81 := u2x1 h.g7.c1020 (neg2 b163)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b57 : v 57 := u2x1 h.g11.c1569 (neg2 b227)
  have b248 : ¬ v 248 := u3x0 h.g12.c1773 (neg2 b110) b30
  have b167 : ¬ v 167 := u2x0 h.g7.c1044 (neg2 b57)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b34 : v 34 := u3x2 h.g12.c1770 (neg2 b247) (neg2 b57)
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b27 : ¬ v 27 := u4x1 h.g2.c329 (neg2 b24) (neg2 b31) (neg2 b34)
  exact u8x8 (d2337 v h) b27 b225 b22 b25 b109 (neg2 b85) b144 (neg2 b90)

theorem d3322 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 80 ∨ v 248 ∨ ¬ v 178 ∨ v 187 ∨ v 25 ∨ v 33 ∨ ¬ v 24 ∨ ¬ v 104 ∨ ¬ v 100 ∨ ¬ v 31 ∨ v 246 ∨ v 242 ∨ v 222 ∨ v 194 ∨ v 186 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b244 : v 244 := u14x2 (d3260 v h) (neg2 b199) (neg2 b80) b248 b25 b33 (neg2 b24) (neg2 b100) (neg2 b31) b246 b242 b222 b194 (neg2 b104)
  have b247 : ¬ v 247 := u3x0 h.g12.c1769 (neg2 b56) b33
  have b135 : v 135 := u2x1 h.g12.c1734 (neg2 b244)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  exact u5x5 (d2760 v h) b14 (neg2 b170) b187 (neg2 b135) b186

theorem d3323 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 193 ∨ ¬ v 58 ∨ ¬ v 201 ∨ ¬ v 105 ∨ v 17 ∨ ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 84 ∨ v 238 ∨ v 190 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b240 : ¬ v 240 := u3x0 h.g11.c1698 (neg2 b105) b15
  have b191 : ¬ v 191 := u9x0 (d2601 v h) (neg2 b58) b17 (neg2 b18) (neg2 b84) (neg2 b201) (neg2 b32) b240 b238
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d3324 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b94 : ¬ v 94 := u2x0 (d3313 v h) b6
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b226 : ¬ v 226 := u2x0 h.g11.c1556 (neg2 b51)
  have b238 : ¬ v 238 := u2x0 h.g11.c1676 (neg2 b51)
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b95 : ¬ v 95 := u5x0 (d3312 v h) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b76 : ¬ v 76 := u5x0 (d3318 v h) (neg2 b51) (neg2 b3) (neg2 b2) (neg2 b1)
  have b91 : ¬ v 91 := u2x0 h.g4.c508 b76
  have b90 : v 90 := u2x0 (d2454 v h) b91
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b162 : ¬ v 162 := u5x0 (d3283 v h) (neg2 b69) (neg2 b51) (neg2 b3) (neg2 b1)
  have b29 : ¬ v 29 := u7x0 (d3321 v h) b162 (neg2 b90) (neg2 b96) (neg2 b51) (neg2 b2) (neg2 b1)
  have b179 : ¬ v 179 := u13x0 (d3259 v h) (neg2 b90) b25 (neg2 b18) b149 b29 (neg2 b100) b144 (neg2 b51) (neg2 b19) (neg2 b86) (neg2 b2) (neg2 b1)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b199 : ¬ v 199 := u18x0 (d3322 v h) (neg2 b80) b248 (neg2 b178) b187 b25 b33 (neg2 b24) (neg2 b104) (neg2 b100) (neg2 b31) b246 b242 b222 b194 b186 (neg2 b3) (neg2 b1)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b81 : v 81 := u2x1 h.g7.c1020 (neg2 b163)
  have b40 : v 40 := u3x2 h.g7.c1026 (neg2 b163) (neg2 b80)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b227 : v 227 := u4x0 (d2473 v h) b228 b226 (neg2 b81)
  have b38 : ¬ v 38 := u4x2 h.g3.c349 (neg2 b24) (neg2 b26) (neg2 b40)
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b57 : v 57 := u2x1 h.g11.c1569 (neg2 b227)
  have b150 : ¬ v 150 := u11x1 (d2342 v h) b38 (neg2 b85) (neg2 b247) (neg2 b80) b109 b25 (neg2 b24) (neg2 b31) b88 (neg2 b90)
  have b34 : v 34 := u7x0 (d2344 v h) (neg2 b57) b29 b249 b33 (neg2 b86) (neg2 b90)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b15 : v 15 := u11x0 (d3323 v h) b193 (neg2 b58) (neg2 b201) (neg2 b105) b17 (neg2 b18) (neg2 b32) (neg2 b84) b238 b190
  have b243 : v 243 := u7x1 (d2493 v h) (neg2 b15) (neg2 b105) (neg2 b96) (neg2 b85) (neg2 b69) (neg2 b51)
  have b27 : ¬ v 27 := u4x1 h.g2.c329 (neg2 b24) (neg2 b31) (neg2 b34)
  exact u3x3 h.g12.c1733 (neg2 b243) (neg2 b57) b27

theorem d3326 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 208 ∨ v 169 ∨ ¬ v 76 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b186 : v 186 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b180 : v 180 := u2x1 h.g8.c1152 (neg2 b186)
  have b74 : ¬ v 74 := u2x1 h.g8.c1159 (neg2 b186)
  have b181 : ¬ v 181 := u3x1 h.g8.c1161 (neg2 b186) b6
  have b206 : ¬ v 206 := u3x0 h.g10.c1378 (neg2 b180) b4
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b54 : v 54 := u2x1 h.g8.c1188 b181
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b207 : ¬ v 207 := u3x0 h.g10.c1387 (neg2 b54) b6
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  exact u5x5 h.g10.c1368 (neg2 b76) b206 b207 b208 b209

theorem d3328 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 192 ∨ v 208 ∨ v 169 ∨ ¬ v 76 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b54 : ¬ v 54 := u3x1 h.g8.c1169 (neg2 b187) b6
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b181 : v 181 := u2x0 h.g8.c1188 b54
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b206 : ¬ v 206 := u3x0 h.g10.c1379 (neg2 b181) b6
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b150 : ¬ v 150 := u3x1 h.g10.c1401 (neg2 b209) b6
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b74 : v 74 := u2x1 h.g7.c1043 (neg2 b167)
  have b190 : v 190 := u4x0 h.g8.c1196 b191 b192 b193
  exact u2x2 h.g8.c1204 (neg2 b190) (neg2 b74)

theorem d3329 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ v 187 ∨ v 186 ∨ v 192 ∨ v 208 ∨ v 149 ∨ ¬ v 76 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b188 : ¬ v 188 := fun z => rejected (Or.inl z)
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b150 : ¬ v 150 := u3x1 h.g8.c1183 (neg2 b189) b6
  have b147 : v 147 := u4x3 (d2466 v h) b148 (neg2 b145) b149
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b74 : v 74 := u2x1 h.g6.c919 (neg2 b147)
  have b190 : ¬ v 190 := u2x0 h.g8.c1204 (neg2 b74)
  have b206 : ¬ v 206 := u2x0 h.g10.c1376 (neg2 b74)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : ¬ v 54 := u8x0 (d3317 v h) b188 (neg2 b76) b208 b206 b186 b6 b4
  exact u2x2 h.g8.c1211 (neg2 b191) b54

theorem d3330 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b6 : ¬ v 6 := u4x0 (d3273 v h) (neg2 b3) (neg2 b1) (neg2 b2)
  have b94 : ¬ v 94 := u2x0 (d3313 v h) b6
  have b51 : ¬ v 51 := u4x0 (d3324 v h) (neg2 b3) (neg2 b2) (neg2 b1)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b80 : ¬ v 80 := u4x0 (d3230 v h) b60 (neg2 b2) (neg2 b1)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b104 : v 104 := u2x1 (d2877 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b95 : ¬ v 95 := u3x0 h.g4.c550 (neg2 b76) b6
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b186 : ¬ v 186 := u6x0 (d3326 v h) b208 b169 (neg2 b76) b6 b4
  have b187 : ¬ v 187 := u7x0 (d3328 v h) b192 b208 b169 (neg2 b76) b6 b4
  have b188 : v 188 := u9x0 (d3329 v h) b187 b186 b192 b208 b149 (neg2 b76) b6 b4
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  have b30 : v 30 := u3x2 h.g5.c711 (neg2 b114) (neg2 b86)
  have b16 : v 16 := u3x2 h.g5.c709 (neg2 b114) (neg2 b84)
  exact u4x4 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b30) (neg2 b32)

theorem d3331 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ v 19 ∨ v 192 ∨ v 128 ∨ v 17 ∨ v 15 ∨ ¬ v 77 ∨ ¬ v 29 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b212 : ¬ v 212 := u3x0 h.g10.c1433 (neg2 b125) b19
  have b129 : v 129 := u3x1 (d3074 v h) (neg2 b125) b128
  have b33 : v 33 := u3x2 h.g6.c804 (neg2 b129) (neg2 b86)
  have b9 : ¬ v 9 := u4x1 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b33)
  have b178 : ¬ v 178 := u3x0 h.g8.c1133 (neg2 b125) b9
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  exact u3x3 h.g10.c1424 (neg2 b211) (neg2 b54) b17

theorem d3332 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 192 ∨ ¬ v 249 ∨ v 128 ∨ v 17 ∨ v 199 ∨ v 15 ∨ ¬ v 77 ∨ ¬ v 29 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b249 : v 249 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b125 : ¬ v 125 := u10x0 (d3331 v h) b19 b192 b128 b17 b15 (neg2 b77) (neg2 b29) b3 (neg2 b1)
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b179 : ¬ v 179 := u3x2 (d3055 v h) (neg2 b201) (neg2 b249)
  have b193 : ¬ v 193 := u3x0 h.g9.c1230 (neg2 b160) b19
  have b213 : ¬ v 213 := u3x0 h.g10.c1440 (neg2 b160) b19
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  exact u5x5 h.g10.c1405 (neg2 b77) b210 b211 b212 b213

theorem d3333 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 19 ∨ ¬ v 99 ∨ ¬ v 95 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u3x0 (d3330 v h) (neg2 b2) (neg2 b1)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b9 : ¬ v 9 := u4x1 h.g0.c30 (neg2 b2) (neg2 b16) (neg2 b19)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b140 : ¬ v 140 := u11x2 (d3254 v h) (neg2 b99) (neg2 b125) (neg2 b91) (neg2 b16) (neg2 b95) (neg2 b51) (neg2 b19) (neg2 b6) (neg2 b2) (neg2 b1)
  have b178 : ¬ v 178 := u3x0 h.g8.c1133 (neg2 b125) b9
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  exact u4x4 h.g7.c1106 b176 b177 b178 b179

theorem d3334 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 249 ∨ v 207 ∨ ¬ v 99 ∨ v 199 ∨ ¬ v 95 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b249 : v 249 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b3 : ¬ v 3 := u3x0 (d3330 v h) (neg2 b2) (neg2 b1)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b10 : ¬ v 10 := u5x2 (d3132 v h) (neg2 b99) (neg2 b19) (neg2 b77) (neg2 b76)
  have b125 : ¬ v 125 := u6x0 (d3333 v h) (neg2 b19) (neg2 b99) (neg2 b95) (neg2 b2) (neg2 b1)
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b179 : ¬ v 179 := u3x2 (d3055 v h) (neg2 b201) (neg2 b249)
  have b209 : ¬ v 209 := u3x0 h.g10.c1403 (neg2 b160) b10
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  exact u3x3 h.g10.c1392 (neg2 b208) (neg2 b105) b3

theorem d3335 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 53 ∨ ¬ v 95 ∨ ¬ v 29 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b3 : ¬ v 3 := u3x0 (d3330 v h) (neg2 b2) (neg2 b1)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b15 : ¬ v 15 := u4x2 h.g0.c22 (neg2 b1) (neg2 b2) (neg2 b16)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b4 : ¬ v 4 := u4x0 h.g1.c134 (neg2 b8) (neg2 b16) (neg2 b18)
  have b17 : ¬ v 17 := u4x2 h.g1.c138 (neg2 b6) (neg2 b8) (neg2 b18)
  have b5 : ¬ v 5 := u4x1 h.g0.c49 (neg2 b2) (neg2 b23) (neg2 b24)
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b19 : ¬ v 19 := u8x0 (d3334 v h) (neg2 b249) b207 (neg2 b99) b199 (neg2 b95) (neg2 b2) (neg2 b1)
  have b192 : v 192 := u11x1 (d3332 v h) b19 (neg2 b249) b128 b17 b199 b15 (neg2 b77) (neg2 b29) b3 (neg2 b1)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b125 : ¬ v 125 := u3x1 h.g8.c1223 (neg2 b192) b19
  have b178 : ¬ v 178 := u3x0 h.g8.c1131 (neg2 b115) b5
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  exact u3x3 (d3055 v h) (neg2 b201) (neg2 b249) (neg2 b179)

theorem d3336 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 100 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b129 : v 129 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr z))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b87 : v 87 := u2x1 h.g6.c799 (neg2 b129)
  have b33 : v 33 := u3x2 h.g6.c804 (neg2 b129) (neg2 b86)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  exact u5x5 (d3065 v h) (neg2 b100) (neg2 b40) (neg2 b87) (neg2 b33) b102

theorem d3337 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 129 ∨ v 157 ∨ v 164 ∨ ¬ v 85 ∨ ¬ v 53 ∨ ¬ v 77 ∨ ¬ v 29 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : ¬ v 3 := u3x0 (d3330 v h) (neg2 b2) (neg2 b1)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b162 : v 162 := u4x1 (d2469 v h) (neg2 b160) b163 b164
  have b74 : v 74 := u2x1 h.g7.c1012 (neg2 b162)
  have b9 : v 9 := u3x2 h.g7.c1014 (neg2 b162) (neg2 b51)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b9) (neg2 b29)
  have b23 : ¬ v 23 := u4x2 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b26)
  have b22 : ¬ v 22 := u4x2 h.g0.c46 (neg2 b1) (neg2 b9) (neg2 b26)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b9) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g0.c106 (neg2 b1) (neg2 b2) (neg2 b43)
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b195 : ¬ v 195 := u3x0 h.g9.c1259 (neg2 b53) b23
  have b243 : ¬ v 243 := u3x0 h.g12.c1729 (neg2 b53) b23
  have b109 : ¬ v 109 := u3x0 h.g5.c679 (neg2 b85) b22
  have b88 : ¬ v 88 := u3x1 h.g4.c641 (neg2 b104) b47
  have b81 : ¬ v 81 := u3x1 h.g4.c514 (neg2 b91) b44
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b158 : ¬ v 158 := u2x0 h.g7.c989 b81
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b138 : v 138 := u2x1 (d3076 v h) (neg2 b135)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b21 : v 21 := u3x2 h.g6.c858 (neg2 b138) (neg2 b77)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b4 : ¬ v 4 := u4x0 h.g1.c137 (neg2 b14) (neg2 b16) (neg2 b21)
  have b245 : ¬ v 245 := u3x0 h.g12.c1742 (neg2 b140) b22
  have b209 : ¬ v 209 := u3x0 h.g10.c1399 (neg2 b140) b3
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b28 : v 28 := u3x2 h.g9.c1270 (neg2 b196) (neg2 b135)
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b25 : v 25 := u3x2 h.g12.c1738 (neg2 b244) (neg2 b120)
  have b8 : v 8 := u3x2 h.g10.c1395 (neg2 b208) (neg2 b120)
  exact u4x4 h.g1.c165 (neg2 b8) (neg2 b14) (neg2 b25) (neg2 b28)

theorem d3338 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 195 ∨ ¬ v 19 ∨ ¬ v 100 ∨ ¬ v 77 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b129 : ¬ v 129 := u3x0 (d3336 v h) (neg2 b100) b3
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b197 : ¬ v 197 := u4x2 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b200)
  have b128 : v 128 := u3x2 (d3074 v h) (neg2 b125) b129
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b10 : v 10 := u3x2 h.g5.c794 (neg2 b128) (neg2 b76)
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b123 : v 123 := u3x2 (d3073 v h) (neg2 b120) b124
  have b18 : v 18 := u3x2 h.g5.c764 (neg2 b123) (neg2 b77)
  have b8 : v 8 := u3x2 h.g5.c763 (neg2 b123) (neg2 b76)
  exact u4x4 h.g1.c142 (neg2 b8) (neg2 b10) (neg2 b18) (neg2 b19)

theorem d3339 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 95 ∨ ¬ v 29 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u3x0 (d3330 v h) (neg2 b2) (neg2 b1)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b99 : ¬ v 99 := u6x0 (d3335 v h) (neg2 b53) (neg2 b95) (neg2 b29) (neg2 b2) (neg2 b1)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b7 : ¬ v 7 := u4x1 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b32)
  have b157 : ¬ v 157 := u3x0 h.g7.c983 (neg2 b51) b7
  have b129 : ¬ v 129 := u3x0 (d3336 v h) (neg2 b100) b3
  have b19 : v 19 := u10x0 (d3337 v h) b129 b157 b164 (neg2 b85) (neg2 b53) (neg2 b77) (neg2 b29) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c30 (neg2 b2) (neg2 b16) (neg2 b19)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b162 : ¬ v 162 := u3x0 h.g7.c1014 (neg2 b51) b9
  have b195 : ¬ v 195 := u3x0 h.g9.c1259 (neg2 b53) b23
  have b200 : ¬ v 200 := u6x0 (d3338 v h) b195 (neg2 b19) (neg2 b100) (neg2 b77) b3
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b179 : ¬ v 179 := u3x0 h.g8.c1140 (neg2 b160) b9
  have b10 : v 10 := u3x2 h.g7.c1022 (neg2 b163) (neg2 b76)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b4 : ¬ v 4 := u4x0 h.g1.c135 (neg2 b10) (neg2 b16) (neg2 b19)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b120 : ¬ v 120 := u3x1 h.g8.c1132 (neg2 b178) b7
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b165 : ¬ v 165 := u5x0 (d2691 v h) (neg2 b29) (neg2 b22) (neg2 b201) (neg2 b197)
  exact u2x2 h.g10.c1398 (neg2 b209) b165

theorem d3340 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 158 ∨ v 255 ∨ ¬ v 193 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b195 : ¬ v 195 := u4x3 h.g13.c2090 (neg2 b95) (neg2 b99) (neg2 b193)
  have b196 : ¬ v 196 := u4x3 h.g13.c2091 (neg2 b95) (neg2 b99) (neg2 b193)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b7 : ¬ v 7 := u4x1 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b18)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b157 : ¬ v 157 := u3x0 h.g7.c983 (neg2 b51) b7
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b159 : v 159 := u4x2 (d2468 v h) b158 (neg2 b155) b157
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b88 : v 88 := u2x1 h.g7.c996 (neg2 b159)
  exact u4x4 (d2475 v h) (neg2 b88) b255 b256 b254

theorem d3341 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 29 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : ¬ v 3 := u3x0 (d3330 v h) (neg2 b2) (neg2 b1)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b15 : ¬ v 15 := u4x2 h.g0.c22 (neg2 b1) (neg2 b2) (neg2 b16)
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b53 : ¬ v 53 := u5x0 (d3339 v h) (neg2 b95) (neg2 b29) (neg2 b2) (neg2 b1)
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b193 : v 193 := u6x2 (d3063 v h) b187 b188 (neg2 b95) (neg2 b91) (neg2 b51)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b140 : ¬ v 140 := u3x1 h.g9.c1227 (neg2 b193) b15
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b192 : ¬ v 192 := u4x3 h.g13.c2001 (neg2 b91) (neg2 b95) (neg2 b189)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b147 : v 147 := u4x3 (d2466 v h) b148 (neg2 b145) b149
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b74 : v 74 := u2x1 h.g6.c919 (neg2 b147)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b255 : ¬ v 255 := u2x0 h.g12.c1839 (neg2 b74)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b44 : ¬ v 44 := u4x3 h.g0.c106 (neg2 b1) (neg2 b2) (neg2 b43)
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b81 : ¬ v 81 := u3x1 h.g4.c514 (neg2 b91) b44
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b158 : ¬ v 158 := u2x0 h.g7.c989 b81
  have b128 : ¬ v 128 := u4x0 (d3129 v h) (neg2 b40) (neg2 b95) (neg2 b76)
  have b99 : ¬ v 99 := u8x0 (d3340 v h) b158 b255 (neg2 b193) (neg2 b95) (neg2 b91) (neg2 b51) (neg2 b2)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b129 : ¬ v 129 := u3x0 (d3336 v h) (neg2 b100) b3
  have b33 : ¬ v 33 := u5x3 (d3065 v h) (neg2 b100) (neg2 b40) (neg2 b87) b102
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b7 : ¬ v 7 := u4x1 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b32)
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b23 : ¬ v 23 := u4x3 h.g0.c43 (neg2 b1) (neg2 b2) (neg2 b22)
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b31 : ¬ v 31 := u9x1 (d3291 v h) (neg2 b178) b23 b7 (neg2 b100) (neg2 b29) b108 (neg2 b95) (neg2 b51)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b80 : v 80 := u6x3 (d3053 v h) (neg2 b150) b33 b31 (neg2 b86) (neg2 b51)
  have b10 : v 10 := u9x3 (d3057 v h) (neg2 b199) b208 b188 b192 b31 (neg2 b16) (neg2 b76) (neg2 b51)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  exact u4x4 h.g1.c202 (neg2 b6) (neg2 b10) (neg2 b38) (neg2 b40)

theorem d3342 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 199 ∨ ¬ v 207 ∨ v 189 ∨ ¬ v 179 ∨ v 129 ∨ ¬ v 19 ∨ v 30 ∨ ¬ v 76 ∨ v 198 ∨ v 186 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c30 (neg2 b2) (neg2 b16) (neg2 b19)
  have b160 : ¬ v 160 := u3x1 h.g8.c1140 (neg2 b179) b9
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b110 : ¬ v 110 := u3x1 h.g9.c1311 (neg2 b200) b30
  have b128 : v 128 := u3x2 (d3074 v h) (neg2 b125) b129
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b10 : v 10 := u3x2 h.g5.c794 (neg2 b128) (neg2 b76)
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b4 : ¬ v 4 := u4x0 h.g1.c135 (neg2 b10) (neg2 b16) (neg2 b19)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  exact u3x3 h.g10.c1386 (neg2 b207) (neg2 b53) b4

theorem d3343 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 16 ∨ v 189 ∨ v 193 ∨ v 119 ∨ ¬ v 24 ∨ ¬ v 26 ∨ v 129 ∨ v 30 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b110 : ¬ v 110 := u3x1 h.g9.c1311 (neg2 b200) b30
  have b128 : v 128 := u3x2 (d3074 v h) (neg2 b125) b129
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b10 : v 10 := u3x2 h.g5.c794 (neg2 b128) (neg2 b76)
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b6 : ¬ v 6 := u4x0 h.g1.c160 (neg2 b10) (neg2 b24) (neg2 b26)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b191 : ¬ v 191 := u3x0 h.g8.c1214 (neg2 b53) b16
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  exact u2x2 h.g8.c1219 (neg2 b192) b115

theorem d3344 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 16 ∨ v 193 ∨ v 241 ∨ v 17 ∨ ¬ v 84 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b238 : ¬ v 238 := u2x0 h.g11.c1676 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b191 : ¬ v 191 := u3x0 h.g8.c1214 (neg2 b53) b16
  have b239 : ¬ v 239 := u3x0 h.g11.c1692 (neg2 b53) b16
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b240 : v 240 := u5x3 h.g11.c1674 (neg2 b84) b238 b239 b241
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  exact u3x3 h.g11.c1700 (neg2 b240) (neg2 b115) b17

theorem d3345 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : ¬ v 3 := u3x0 (d3330 v h) (neg2 b2) (neg2 b1)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b95 : ¬ v 95 := u4x0 (d3341 v h) (neg2 b29) (neg2 b2) (neg2 b1)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b129 : ¬ v 129 := u3x0 (d3336 v h) (neg2 b100) b3
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b22 : ¬ v 22 := u5x2 (d2692 v h) (neg2 b96) (neg2 b29) (neg2 b86) (neg2 b85)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b241 : ¬ v 241 := u3x0 h.g11.c1705 (neg2 b140) b15
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b209 : ¬ v 209 := u3x0 h.g10.c1399 (neg2 b140) b3
  have b189 : ¬ v 189 := u3x0 h.g8.c1182 (neg2 b140) b3
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b199 : ¬ v 199 := u7x0 (d2792 v h) (neg2 b57) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b16 : ¬ v 16 := u12x0 (d3342 v h) b199 (neg2 b207) b189 (neg2 b179) b129 (neg2 b19) b30 (neg2 b76) b198 b186 (neg2 b2)
  have b200 : ¬ v 200 := u10x0 (d3343 v h) b16 b189 b193 b119 (neg2 b24) (neg2 b26) b129 b30 b3
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b23 : ¬ v 23 := u4x2 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b26)
  have b53 : ¬ v 53 := u7x0 (d3344 v h) b16 b193 b241 b17 (neg2 b84) (neg2 b51)
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b244 : ¬ v 244 := u3x0 h.g12.c1736 (neg2 b110) b23
  have b196 : ¬ v 196 := u3x0 h.g9.c1266 (neg2 b110) b23
  exact u7x7 (d2486 v h) (neg2 b140) b244 b196 b22 b25 (neg2 b85) (neg2 b51)

theorem d3346 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 29 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr z))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b209 : ¬ v 209 := u3x0 h.g10.c1399 (neg2 b140) b3
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b129 : ¬ v 129 := u3x0 (d3336 v h) (neg2 b100) b3
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b199 : ¬ v 199 := u7x0 (d2792 v h) (neg2 b57) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b128 : v 128 := u3x2 (d3074 v h) (neg2 b125) b129
  have b248 : ¬ v 248 := u3x0 h.g12.c1776 (neg2 b125) b33
  have b10 : v 10 := u3x2 h.g5.c794 (neg2 b128) (neg2 b76)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b6 : ¬ v 6 := u4x0 h.g1.c160 (neg2 b10) (neg2 b24) (neg2 b26)
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b14 : v 14 := u3x2 h.g10.c1390 (neg2 b207) (neg2 b58)
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : v 192 := u8x2 (d3139 v h) (neg2 b200) (neg2 b14) b29 (neg2 b96) (neg2 b104) (neg2 b76) (neg2 b51)
  exact u2x2 h.g8.c1219 (neg2 b192) b115

theorem d3347 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 100 ∨ v 193 ∨ ¬ v 95 ∨ v 201 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b114 : ¬ v 114 := u3x0 h.g5.c710 (neg2 b85) b23
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b187 : v 187 := u6x0 (d3063 v h) b188 b193 (neg2 b95) (neg2 b91) (neg2 b51)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b195 : ¬ v 195 := u3x0 h.g9.c1259 (neg2 b53) b23
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b200 : ¬ v 200 := u6x0 (d3338 v h) b195 (neg2 b19) (neg2 b100) (neg2 b77) b3
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d3348 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 213 ∨ v 193 ∨ v 29 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3346 v h) b29 b3
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b189 : ¬ v 189 := u3x0 h.g8.c1182 (neg2 b140) b3
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b129 : ¬ v 129 := u3x0 (d3336 v h) (neg2 b100) b3
  have b19 : ¬ v 19 := u6x0 (d3347 v h) (neg2 b100) b193 (neg2 b95) b201 b3
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b87 : v 87 := u7x0 (d3094 v h) b213 b201 (neg2 b77) b128 b19 (neg2 b51)
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b33 : ¬ v 33 := u5x3 (d3065 v h) (neg2 b100) (neg2 b40) (neg2 b87) b102
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b247 : ¬ v 247 := u6x4 (d3092 v h) b33 b128 b198 b201 (neg2 b86)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b80 : v 80 := u5x0 (d3214 v h) b247 (neg2 b86) (neg2 b51) b29
  have b30 : v 30 := u6x0 (d3134 v h) (neg2 b199) b189 b113 (neg2 b86) b186
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  exact u4x4 h.g3.c386 (neg2 b30) (neg2 b32) (neg2 b37) (neg2 b39)

theorem d3349 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b3 : ¬ v 3 := u3x0 (d3330 v h) (neg2 b2) (neg2 b1)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b29 : ¬ v 29 := u3x0 (d3345 v h) (neg2 b2) (neg2 b1)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b189 : ¬ v 189 := u3x0 h.g8.c1182 (neg2 b140) b3
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b96 : ¬ v 96 := u3x0 (d3346 v h) b29 b3
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b15 : ¬ v 15 := u4x2 h.g0.c22 (neg2 b1) (neg2 b2) (neg2 b16)
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b100 : ¬ v 100 := u5x0 (d3348 v h) b213 b193 b29 b3
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b247 : v 247 := u5x1 (d3214 v h) b80 (neg2 b86) (neg2 b51) b29
  have b30 : ¬ v 30 := u9x2 (d3109 v h) b80 (neg2 b142) (neg2 b140) b201 (neg2 b247) (neg2 b95) (neg2 b91) (neg2 b51)
  exact u6x6 (d3069 v h) b30 b189 (neg2 b247) b113 (neg2 b86) b186

theorem d3350 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 201 ∨ v 193 ∨ v 241 ∨ v 189 ∨ v 17 ∨ ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 84 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b238 : ¬ v 238 := u2x0 h.g11.c1676 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b53 : ¬ v 53 := u7x0 (d3344 v h) b16 b193 b241 b17 (neg2 b84) (neg2 b51)
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b192 : ¬ v 192 := u3x0 h.g8.c1221 (neg2 b110) b16
  have b240 : ¬ v 240 := u3x0 h.g11.c1699 (neg2 b110) b16
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b239 : v 239 := u5x2 h.g11.c1674 (neg2 b84) b238 b240 b241
  have b58 : ¬ v 58 := u9x1 (d2601 v h) (neg2 b191) b17 (neg2 b18) (neg2 b84) (neg2 b201) (neg2 b32) b240 b238
  exact u2x2 h.g11.c1689 (neg2 b239) b58

theorem d3351 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 16 ∨ ¬ v 207 ∨ v 245 ∨ v 197 ∨ ¬ v 26 ∨ ¬ v 19 ∨ ¬ v 96 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b12 : v 12 := u3x2 h.g8.c1172 (neg2 b187) (neg2 b57)
  have b195 : ¬ v 195 := u3x0 h.g9.c1259 (neg2 b53) b23
  have b243 : ¬ v 243 := u3x0 h.g12.c1729 (neg2 b53) b23
  have b4 : v 4 := u3x2 h.g10.c1386 (neg2 b207) (neg2 b53)
  have b20 : ¬ v 20 := u4x3 h.g1.c136 (neg2 b4) (neg2 b12) (neg2 b16)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b191 : ¬ v 191 := u3x0 h.g8.c1217 (neg2 b57) b20
  have b135 : ¬ v 135 := u8x2 (d2590 v h) (neg2 b196) b191 (neg2 b19) (neg2 b96) (neg2 b26) (neg2 b100) b190
  exact u2x2 h.g12.c1734 (neg2 b244) b135

theorem d3352 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 207 ∨ v 189 ∨ ¬ v 140 ∨ v 22 ∨ ¬ v 26 ∨ ¬ v 19 ∨ ¬ v 96 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b245 : ¬ v 245 := u3x0 h.g12.c1742 (neg2 b140) b22
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b187 : ¬ v 187 := u9x0 (d3351 v h) (neg2 b16) (neg2 b207) b245 b197 (neg2 b26) (neg2 b19) (neg2 b96) (neg2 b51)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b244 : ¬ v 244 := u3x0 h.g12.c1736 (neg2 b110) b23
  have b196 : ¬ v 196 := u3x0 h.g9.c1266 (neg2 b110) b23
  exact u7x7 (d2486 v h) (neg2 b140) b244 b196 b22 b25 (neg2 b85) (neg2 b51)

theorem d3353 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 29 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr z))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b129 : ¬ v 129 := u3x0 (d3336 v h) (neg2 b100) b3
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b22 : ¬ v 22 := u5x2 (d2692 v h) (neg2 b96) (neg2 b29) (neg2 b86) (neg2 b85)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b209 : ¬ v 209 := u3x0 h.g10.c1399 (neg2 b140) b3
  have b189 : ¬ v 189 := u3x0 h.g8.c1182 (neg2 b140) b3
  have b241 : ¬ v 241 := u3x0 h.g11.c1705 (neg2 b140) b15
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b199 : ¬ v 199 := u7x0 (d2792 v h) (neg2 b57) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b16 : ¬ v 16 := u9x0 (d3352 v h) (neg2 b207) b189 (neg2 b140) b22 (neg2 b26) (neg2 b19) (neg2 b96) (neg2 b51)
  have b53 : ¬ v 53 := u7x0 (d3344 v h) b16 b193 b241 b17 (neg2 b84) (neg2 b51)
  have b201 : ¬ v 201 := u10x1 (d3350 v h) b16 b193 b241 b189 b17 (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b51)
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b30 : v 30 := u10x8 (d3343 v h) (neg2 b200) b16 b189 b193 b119 (neg2 b24) (neg2 b26) b129 b3
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b23 : ¬ v 23 := u4x0 h.g2.c322 (neg2 b24) (neg2 b30) (neg2 b31)
  have b244 : ¬ v 244 := u3x0 h.g12.c1736 (neg2 b110) b23
  have b196 : ¬ v 196 := u3x0 h.g9.c1266 (neg2 b110) b23
  exact u7x7 (d2486 v h) (neg2 b140) b244 b196 b22 b25 (neg2 b85) (neg2 b51)

theorem d3354 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 243 ∨ v 195 ∨ ¬ v 19 ∨ ¬ v 160 ∨ v 7 ∨ ¬ v 26 ∨ v 124 ∨ ¬ v 85 ∨ ¬ v 77 ∨ ¬ v 51 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b155 : ¬ v 155 := u3x1 h.g8.c1139 (neg2 b179) b7
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b22 : ¬ v 22 := u4x2 h.g0.c46 (neg2 b1) (neg2 b9) (neg2 b26)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b245 : ¬ v 245 := u3x0 h.g12.c1742 (neg2 b140) b22
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b123 : v 123 := u3x2 (d3073 v h) (neg2 b120) b124
  have b25 : v 25 := u3x2 h.g12.c1738 (neg2 b244) (neg2 b120)
  have b18 : v 18 := u3x2 h.g5.c764 (neg2 b123) (neg2 b77)
  exact u4x4 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b25) (neg2 b26)

theorem d3355 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 160 ∨ ¬ v 100 ∨ ¬ v 29 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b7 : ¬ v 7 := u4x1 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b32)
  have b157 : ¬ v 157 := u3x0 h.g7.c983 (neg2 b51) b7
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3353 v h) (neg2 b29) b3
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b147 : ¬ v 147 := u3x0 h.g6.c921 (neg2 b51) b2
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b114 : ¬ v 114 := u3x0 h.g5.c710 (neg2 b85) b23
  have b149 : ¬ v 149 := u3x0 h.g6.c938 (neg2 b85) b23
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b195 : ¬ v 195 := u3x0 h.g9.c1259 (neg2 b53) b23
  have b243 : ¬ v 243 := u3x0 h.g12.c1729 (neg2 b53) b23
  have b179 : ¬ v 179 := u12x0 (d3354 v h) b243 b195 (neg2 b19) (neg2 b160) b7 (neg2 b26) b124 (neg2 b85) (neg2 b77) (neg2 b51) (neg2 b1)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b120 : ¬ v 120 := u3x1 h.g8.c1132 (neg2 b178) b7
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b25 : ¬ v 25 := u4x1 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b18 : ¬ v 18 := u4x0 h.g2.c289 (neg2 b19) (neg2 b39) (neg2 b40)
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b158 : v 158 := u4x0 (d2468 v h) (neg2 b155) b159 b157
  exact u3x3 h.g7.c992 (neg2 b158) (neg2 b77) b18

theorem d3356 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 187 ∨ v 197 ∨ v 124 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d3357 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 8 ∨ ¬ v 53 ∨ v 209 ∨ v 189 ∨ v 249 ∨ ¬ v 32 ∨ ¬ v 95 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b4 : ¬ v 4 := u4x0 h.g1.c134 (neg2 b8) (neg2 b16) (neg2 b18)
  have b247 : ¬ v 247 := u6x2 (d3069 v h) b30 b189 b113 (neg2 b86) b186
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b14 : v 14 := u3x2 h.g10.c1397 (neg2 b208) (neg2 b135)
  have b138 : v 138 := u2x1 (d3076 v h) (neg2 b135)
  have b21 : ¬ v 21 := u4x3 h.g1.c144 (neg2 b8) (neg2 b14) (neg2 b18)
  exact u3x3 h.g6.c858 (neg2 b138) (neg2 b77) b21

theorem d3358 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 197 ∨ v 209 ∨ v 189 ∨ v 249 ∨ v 213 ∨ v 193 ∨ ¬ v 100 ∨ ¬ v 95 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b8 : v 8 := u5x0 (d3356 v h) (neg2 b187) b197 b124 b3
  have b18 : ¬ v 18 := u9x0 (d3357 v h) (neg2 b8) (neg2 b53) b209 b189 b249 (neg2 b32) (neg2 b95) b3
  have b123 : ¬ v 123 := u3x0 h.g5.c764 (neg2 b77) b18
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b23 : v 23 := u3x2 h.g9.c1259 (neg2 b195) (neg2 b53)
  have b191 : ¬ v 191 := u3x0 h.g8.c1215 (neg2 b55) b18
  have b211 : ¬ v 211 := u3x0 h.g10.c1425 (neg2 b55) b18
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b130 : v 130 := u2x1 h.g10.c1428 (neg2 b212)
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b20 : v 20 := u3x2 h.g8.c1224 (neg2 b192) (neg2 b130)
  have b27 : v 27 := u3x2 h.g6.c835 (neg2 b134) (neg2 b85)
  exact u4x4 h.g2.c241 (neg2 b16) (neg2 b20) (neg2 b23) (neg2 b27)

theorem d3359 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 100 ∨ ¬ v 29 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3353 v h) (neg2 b29) b3
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b147 : ¬ v 147 := u3x0 h.g6.c921 (neg2 b51) b2
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b19 : ¬ v 19 := u6x0 (d3355 v h) (neg2 b160) (neg2 b100) (neg2 b29) b3 (neg2 b1)
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  have b193 : ¬ v 193 := u3x0 h.g9.c1230 (neg2 b160) b19
  have b213 : ¬ v 213 := u3x0 h.g10.c1440 (neg2 b160) b19
  have b162 : v 162 := u4x1 (d2469 v h) (neg2 b160) b163 b164
  have b74 : v 74 := u2x1 h.g7.c1012 (neg2 b162)
  have b9 : v 9 := u3x2 h.g7.c1014 (neg2 b162) (neg2 b51)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b9) (neg2 b29)
  have b22 : ¬ v 22 := u4x2 h.g0.c46 (neg2 b1) (neg2 b9) (neg2 b26)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b43)
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b109 : ¬ v 109 := u3x0 h.g5.c679 (neg2 b85) b22
  have b88 : ¬ v 88 := u3x1 h.g4.c601 (neg2 b100) b46
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b209 : ¬ v 209 := u3x0 h.g10.c1399 (neg2 b140) b3
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b187 : ¬ v 187 := u10x0 (d3358 v h) b197 b209 b189 b249 b213 b193 (neg2 b100) (neg2 b95) b3
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b188 : v 188 := u6x1 (d3063 v h) b187 b193 (neg2 b95) (neg2 b91) (neg2 b51)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  have b87 : v 87 := u2x1 h.g5.c706 (neg2 b114)
  have b30 : v 30 := u3x2 h.g5.c711 (neg2 b114) (neg2 b86)
  have b23 : v 23 := u3x2 h.g5.c710 (neg2 b114) (neg2 b85)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b18 : ¬ v 18 := u4x1 h.g2.c260 (neg2 b16) (neg2 b30) (neg2 b32)
  have b25 : ¬ v 25 := u4x1 h.g2.c323 (neg2 b23) (neg2 b30) (neg2 b32)
  have b37 : ¬ v 37 := u4x2 h.g3.c345 (neg2 b23) (neg2 b26) (neg2 b40)
  have b120 : ¬ v 120 := u3x1 h.g8.c1222 (neg2 b192) b18
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b244 : v 244 := u7x1 (d2486 v h) (neg2 b140) b196 b22 b25 (neg2 b85) (neg2 b51)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  exact u2x2 h.g12.c1734 (neg2 b244) b135

theorem d3360 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 53 ∨ v 201 ∨ ¬ v 100 ∨ ¬ v 77 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b195 : ¬ v 195 := u3x0 h.g9.c1259 (neg2 b53) b23
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b200 : ¬ v 200 := u6x0 (d3338 v h) b195 (neg2 b19) (neg2 b100) (neg2 b77) b3
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d3361 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 201 ∨ ¬ v 100 ∨ ¬ v 29 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b129 : ¬ v 129 := u3x0 (d3336 v h) (neg2 b100) b3
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3353 v h) (neg2 b29) b3
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b19 : ¬ v 19 := u6x0 (d3360 v h) (neg2 b53) b201 (neg2 b100) (neg2 b77) b3
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b195 : v 195 := u5x3 (d2436 v h) (neg2 b100) (neg2 b199) (neg2 b104) b194
  have b196 : ¬ v 196 := u4x2 h.g14.c2158 (neg2 b100) (neg2 b104) (neg2 b199)
  have b30 : v 30 := u3x2 h.g9.c1304 (neg2 b199) (neg2 b53)
  have b191 : ¬ v 191 := u3x0 h.g8.c1216 (neg2 b56) b19
  have b10 : v 10 := u3x2 h.g8.c1171 (neg2 b187) (neg2 b56)
  have b23 : v 23 := u3x2 h.g9.c1259 (neg2 b195) (neg2 b53)
  have b15 : ¬ v 15 := u4x0 h.g2.c253 (neg2 b16) (neg2 b29) (neg2 b30)
  have b25 : ¬ v 25 := u4x1 h.g2.c323 (neg2 b23) (neg2 b30) (neg2 b32)
  have b24 : ¬ v 24 := u4x2 h.g1.c160 (neg2 b6) (neg2 b10) (neg2 b26)
  have b22 : ¬ v 22 := u4x0 h.g2.c316 (neg2 b23) (neg2 b29) (neg2 b30)
  have b109 : ¬ v 109 := u3x0 h.g5.c679 (neg2 b85) b22
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b244 : v 244 := u7x1 (d2486 v h) (neg2 b140) b196 b22 b25 (neg2 b85) (neg2 b51)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b115 : ¬ v 115 := u3x1 h.g12.c1737 (neg2 b244) b24
  exact u2x2 h.g8.c1219 (neg2 b192) b115

theorem d3362 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 187 ∨ ¬ v 85 ∨ v 113 ∨ v 148 ∨ v 147 ∨ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b114 : ¬ v 114 := u3x0 h.g5.c710 (neg2 b85) b23
  have b149 : ¬ v 149 := u3x0 h.g6.c938 (neg2 b85) b23
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d3363 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 196 ∨ ¬ v 199 ∨ ¬ v 23 ∨ v 191 ∨ ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 29 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3353 v h) (neg2 b29) b3
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b19 : ¬ v 19 := u4x1 h.g2.c240 (neg2 b16) (neg2 b23) (neg2 b26)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b211 : ¬ v 211 := u3x0 h.g10.c1426 (neg2 b56) b19
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b189 : ¬ v 189 := u3x0 h.g8.c1182 (neg2 b140) b3
  have b30 : v 30 := u6x0 (d3134 v h) (neg2 b199) b189 b113 (neg2 b86) b186
  have b15 : ¬ v 15 := u4x0 h.g2.c253 (neg2 b16) (neg2 b29) (neg2 b30)
  have b25 : ¬ v 25 := u4x1 h.g2.c323 (neg2 b23) (neg2 b30) (neg2 b32)
  have b22 : ¬ v 22 := u4x0 h.g2.c316 (neg2 b23) (neg2 b29) (neg2 b30)
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b213 : ¬ v 213 := u3x0 h.g10.c1436 (neg2 b140) b15
  have b244 : v 244 := u7x1 (d2486 v h) (neg2 b140) b196 b22 b25 (neg2 b85) (neg2 b51)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b17 : v 17 := u3x2 h.g10.c1431 (neg2 b212) (neg2 b115)
  have b24 : v 24 := u3x2 h.g12.c1737 (neg2 b244) (neg2 b115)
  exact u4x4 h.g2.c238 (neg2 b16) (neg2 b17) (neg2 b23) (neg2 b24)

theorem d3364 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 29 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3353 v h) (neg2 b29) b3
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b147 : ¬ v 147 := u3x0 h.g6.c921 (neg2 b51) b2
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b129 : ¬ v 129 := u3x0 (d3336 v h) (neg2 b100) b3
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b160 : ¬ v 160 := u5x0 (d3359 v h) (neg2 b100) (neg2 b29) b3 (neg2 b1)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b187 : ¬ v 187 := u5x0 (d3361 v h) b201 (neg2 b100) (neg2 b29) b3
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b23 : v 23 := u7x0 (d3362 v h) b187 (neg2 b85) b113 b148 b147 b186
  have b19 : ¬ v 19 := u4x1 h.g2.c240 (neg2 b16) (neg2 b23) (neg2 b26)
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b196 : ¬ v 196 := u4x2 h.g14.c2158 (neg2 b100) (neg2 b104) (neg2 b199)
  have b140 : ¬ v 140 := u9x0 (d3363 v h) b196 (neg2 b199) (neg2 b23) b191 (neg2 b32) (neg2 b85) (neg2 b29) b3
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b188 : ¬ v 188 := u3x0 h.g8.c1175 (neg2 b105) b3
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b30 : ¬ v 30 := u4x3 h.g2.c316 (neg2 b22) (neg2 b23) (neg2 b29)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  exact u4x4 (d2466 v h) b148 (neg2 b145) b149 b147

theorem d3365 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 53 ∨ ¬ v 160 ∨ ¬ v 99 ∨ ¬ v 77 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b4 : ¬ v 4 := u4x0 h.g1.c134 (neg2 b8) (neg2 b16) (neg2 b18)
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b36 : ¬ v 36 := u3x2 (d3152 v h) (neg2 b91) (neg2 b60)
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b10 : ¬ v 10 := u5x2 (d3132 v h) (neg2 b99) (neg2 b19) (neg2 b77) (neg2 b76)
  have b209 : ¬ v 209 := u3x0 h.g10.c1403 (neg2 b160) b10
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b105 : ¬ v 105 := u3x1 h.g10.c1392 (neg2 b208) b3
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b87 : v 87 := u2x1 h.g6.c831 (neg2 b134)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b37 : ¬ v 37 := u4x2 h.g2.c282 (neg2 b16) (neg2 b19) (neg2 b40)
  have b253 : ¬ v 253 := u3x0 h.g12.c1817 (neg2 b140) b36
  have b251 : ¬ v 251 := u3x0 h.g12.c1803 (neg2 b53) b37
  exact u4x4 (d2474 v h) b251 (neg2 b87) b250 b253

theorem d3366 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 201 ∨ ¬ v 29 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3353 v h) (neg2 b29) b3
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b100 : ¬ v 100 := u4x0 (d3364 v h) (neg2 b29) b3 (neg2 b1)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b249 : ¬ v 249 := u3x1 (d3055 v h) (neg2 b201) (neg2 b179)
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b189 : ¬ v 189 := u3x0 h.g8.c1182 (neg2 b140) b3
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b9) (neg2 b29)
  have b31 : v 31 := u6x0 (d3114 v h) b80 b33 (neg2 b247) (neg2 b86) (neg2 b51)
  have b30 : v 30 := u6x0 (d3069 v h) b189 (neg2 b247) b113 (neg2 b86) b186
  exact u4x4 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d3367 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 201 ∨ ¬ v 29 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b179 : ¬ v 179 := u5x0 (d3366 v h) (neg2 b201) (neg2 b29) b3 (neg2 b1)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3353 v h) (neg2 b29) b3
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b100 : ¬ v 100 := u4x0 (d3364 v h) (neg2 b29) b3 (neg2 b1)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b4 : ¬ v 4 := u4x0 h.g1.c134 (neg2 b8) (neg2 b16) (neg2 b18)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b19 : ¬ v 19 := u6x0 (d3365 v h) (neg2 b53) (neg2 b160) (neg2 b99) (neg2 b77) b3
  have b213 : ¬ v 213 := u3x0 h.g10.c1440 (neg2 b160) b19
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b34 : v 34 := u3x2 h.g9.c1321 (neg2 b201) (neg2 b165)
  have b11 : ¬ v 11 := u4x1 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b34)
  have b167 : ¬ v 167 := u3x0 h.g7.c1045 (neg2 b51) b11
  have b130 : ¬ v 130 := u3x1 h.g8.c1134 (neg2 b178) b11
  have b169 : v 169 := u3x0 (d2470 v h) (neg2 b165) b167
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b88 : v 88 := u2x1 h.g7.c1059 (neg2 b169)
  have b41 : v 41 := u3x2 h.g7.c1065 (neg2 b169) (neg2 b87)
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b255 : v 255 := u4x1 (d2475 v h) (neg2 b88) b256 b254
  have b48 : ¬ v 48 := u5x2 (d2200 v h) (neg2 b104) (neg2 b41) (neg2 b88) (neg2 b87)
  have b57 : v 57 := u2x1 h.g10.c1420 (neg2 b211)
  exact u3x3 h.g13.c1845 (neg2 b255) (neg2 b57) b48

theorem d3368 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 29 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b100 : ¬ v 100 := u4x0 (d3364 v h) (neg2 b29) b3 (neg2 b1)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3353 v h) (neg2 b29) b3
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b179 : ¬ v 179 := u5x0 (d3366 v h) (neg2 b201) (neg2 b29) b3 (neg2 b1)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b188 : ¬ v 188 := u3x0 h.g8.c1175 (neg2 b105) b3
  have b53 : ¬ v 53 := u5x0 (d3367 v h) (neg2 b201) (neg2 b29) b3 (neg2 b1)
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b193 : v 193 := u6x2 (d3063 v h) b187 b188 (neg2 b95) (neg2 b91) (neg2 b51)
  have b10 : v 10 := u3x2 h.g8.c1185 (neg2 b189) (neg2 b160)
  have b19 : v 19 := u3x2 h.g9.c1230 (neg2 b193) (neg2 b160)
  exact u5x5 (d3132 v h) (neg2 b99) (neg2 b19) (neg2 b10) (neg2 b77) (neg2 b76)

theorem d3369 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 187 ∨ ¬ v 29 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b100 : ¬ v 100 := u4x0 (d3364 v h) (neg2 b29) b3 (neg2 b1)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3353 v h) (neg2 b29) b3
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b4 : ¬ v 4 := u4x0 h.g1.c134 (neg2 b8) (neg2 b16) (neg2 b18)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b201 : ¬ v 201 := u4x0 (d3368 v h) (neg2 b29) b3 (neg2 b1)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b56 : ¬ v 56 := u3x1 h.g8.c1171 (neg2 b187) b10
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b129 : v 129 := u3x1 (d3074 v h) (neg2 b125) b128
  have b208 : ¬ v 208 := u3x0 h.g10.c1396 (neg2 b125) b10
  have b33 : v 33 := u3x2 h.g6.c804 (neg2 b129) (neg2 b86)
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b9 : ¬ v 9 := u4x1 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b33)
  have b140 : ¬ v 140 := u3x1 h.g10.c1399 (neg2 b209) b3
  have b178 : ¬ v 178 := u3x0 h.g8.c1133 (neg2 b125) b9
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  exact u4x4 h.g7.c1106 b176 b177 b178 b179

theorem d3370 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ ¬ v 187 ∨ v 201 ∨ v 80 ∨ ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 95 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b4 : ¬ v 4 := u4x0 h.g1.c134 (neg2 b8) (neg2 b16) (neg2 b18)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b36 : ¬ v 36 := u3x2 (d3152 v h) (neg2 b91) (neg2 b60)
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b209 : ¬ v 209 := u3x0 h.g10.c1399 (neg2 b140) b3
  have b189 : ¬ v 189 := u3x0 h.g8.c1182 (neg2 b140) b3
  have b253 : ¬ v 253 := u3x0 h.g12.c1817 (neg2 b140) b36
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b87 : v 87 := u2x1 h.g6.c831 (neg2 b134)
  have b144 : ¬ v 144 := u3x0 h.g6.c909 (neg2 b87) b36
  have b251 : v 251 := u4x0 (d2474 v h) (neg2 b87) b250 b253
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b58 : v 58 := u2x1 h.g12.c1800 (neg2 b251)
  have b172 : ¬ v 172 := u2x0 h.g7.c1076 (neg2 b58)
  have b14 : v 14 := u3x2 h.g8.c1173 (neg2 b187) (neg2 b58)
  have b21 : ¬ v 21 := u4x3 h.g1.c144 (neg2 b8) (neg2 b14) (neg2 b18)
  have b173 : ¬ v 173 := u3x0 h.g7.c1086 (neg2 b77) b21
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b30 : ¬ v 30 := u9x2 (d3109 v h) b80 (neg2 b142) (neg2 b140) b201 (neg2 b247) (neg2 b95) (neg2 b91) (neg2 b51)
  exact u6x6 (d3069 v h) b30 b189 (neg2 b247) b113 (neg2 b86) b186

theorem d3371 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 178 ∨ v 128 ∨ ¬ v 29 ∨ ¬ v 86 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b129 : v 129 := u3x1 (d3074 v h) (neg2 b125) b128
  have b9 : v 9 := u3x2 h.g8.c1133 (neg2 b178) (neg2 b125)
  have b33 : v 33 := u3x2 h.g6.c804 (neg2 b129) (neg2 b86)
  exact u4x4 h.g0.c67 (neg2 b1) (neg2 b9) (neg2 b29) (neg2 b33)

theorem d3372 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 29 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b201 : ¬ v 201 := u4x0 (d3368 v h) (neg2 b29) b3 (neg2 b1)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3353 v h) (neg2 b29) b3
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b100 : ¬ v 100 := u4x0 (d3364 v h) (neg2 b29) b3 (neg2 b1)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b17 : ¬ v 17 := u4x2 h.g1.c138 (neg2 b6) (neg2 b8) (neg2 b18)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b10 : v 10 := u5x0 (d3369 v h) (neg2 b187) (neg2 b29) b3 (neg2 b1)
  have b19 : ¬ v 19 := u5x1 (d3132 v h) (neg2 b99) (neg2 b10) (neg2 b77) (neg2 b76)
  have b140 : ¬ v 140 := u8x0 (d3370 v h) (neg2 b187) b201 b80 (neg2 b8) (neg2 b18) (neg2 b95) b3
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b125 : ¬ v 125 := u6x0 (d3371 v h) (neg2 b178) b128 (neg2 b29) (neg2 b86) (neg2 b1)
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b30 : v 30 := u3x2 h.g9.c1304 (neg2 b199) (neg2 b53)
  have b193 : v 193 := u8x4 (d2753 v h) (neg2 b199) b19 (neg2 b53) (neg2 b16) (neg2 b29) (neg2 b105) b190
  have b211 : ¬ v 211 := u3x0 h.g10.c1426 (neg2 b56) b19
  have b15 : ¬ v 15 := u4x0 h.g2.c253 (neg2 b16) (neg2 b29) (neg2 b30)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b213 : ¬ v 213 := u3x0 h.g10.c1438 (neg2 b150) b17
  exact u5x5 h.g10.c1405 (neg2 b77) b210 b211 b212 b213

theorem d3373 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 191 ∨ v 118 ∨ ¬ v 24 ∨ ¬ v 23 ∨ ¬ v 95 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b188 : v 188 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b193 : ¬ v 193 := u7x2 (d2367 v h) (neg2 b24) (neg2 b23) (neg2 b91) (neg2 b51) (neg2 b95) (neg2 b188)
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b30 : v 30 := u3x2 h.g5.c711 (neg2 b114) (neg2 b86)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b31 : ¬ v 31 := u4x3 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30)
  have b119 : v 119 := u3x1 (d3072 v h) (neg2 b115) b118
  exact u3x3 h.g5.c742 (neg2 b119) (neg2 b86) b31

theorem d3374 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b147 : ¬ v 147 := u3x0 h.g6.c921 (neg2 b51) b2
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b96 : ¬ v 96 := u3x0 (d3353 v h) (neg2 b29) b3
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b100 : ¬ v 100 := u4x0 (d3364 v h) (neg2 b29) b3 (neg2 b1)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b187 : ¬ v 187 := u4x0 (d3372 v h) (neg2 b29) b3 (neg2 b1)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b188 : ¬ v 188 := u7x0 (d3373 v h) b191 b118 (neg2 b24) (neg2 b23) (neg2 b95) b3
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b195 : ¬ v 195 := u4x3 h.g13.c2030 (neg2 b91) (neg2 b99) (neg2 b189)
  have b196 : ¬ v 196 := u4x3 h.g13.c2031 (neg2 b91) (neg2 b99) (neg2 b189)
  have b179 : ¬ v 179 := u3x0 h.g8.c1137 (neg2 b145) b2
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b32 : ¬ v 32 := u4x3 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b30)
  have b31 : ¬ v 31 := u4x3 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30)
  have b159 : ¬ v 159 := u3x0 h.g7.c1001 (neg2 b86) b32
  have b157 : ¬ v 157 := u8x5 (d2420 v h) (neg2 b99) b31 (neg2 b95) (neg2 b91) (neg2 b197) (neg2 b178) (neg2 b51)
  exact u4x4 (d2468 v h) b158 (neg2 b155) b159 b157

theorem d3375 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 187 ∨ v 209 ∨ v 201 ∨ ¬ v 77 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b129 : ¬ v 129 := u3x0 (d3336 v h) (neg2 b100) b3
  have b19 : ¬ v 19 := u6x0 (d3360 v h) (neg2 b53) b201 (neg2 b100) (neg2 b77) b3
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b195 : v 195 := u5x3 (d2436 v h) (neg2 b100) (neg2 b199) (neg2 b104) b194
  have b207 : ¬ v 207 := u3x0 (d3130 v h) (neg2 b187) (neg2 b199)
  have b30 : v 30 := u3x2 h.g9.c1304 (neg2 b199) (neg2 b53)
  have b23 : v 23 := u3x2 h.g9.c1259 (neg2 b195) (neg2 b53)
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b34 : v 34 := u3x2 h.g6.c836 (neg2 b134) (neg2 b86)
  have b27 : v 27 := u3x2 h.g6.c835 (neg2 b134) (neg2 b85)
  exact u4x4 h.g2.c325 (neg2 b23) (neg2 b27) (neg2 b30) (neg2 b34)

theorem d3376 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 201 ∨ ¬ v 140 ∨ ¬ v 95 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b209 : ¬ v 209 := u3x0 h.g10.c1399 (neg2 b140) b3
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b100 : ¬ v 100 := u6x0 (d3375 v h) (neg2 b187) b209 b201 (neg2 b77) b3
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  exact u8x8 (d3370 v h) (neg2 b140) (neg2 b187) b201 b80 (neg2 b8) (neg2 b18) (neg2 b95) b3

theorem d3377 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 128 ∨ ¬ v 30 ∨ ¬ v 87 ∨ v 201 ∨ v 29 ∨ ¬ v 91 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b33 : ¬ v 33 := u5x3 (d3065 v h) (neg2 b100) (neg2 b40) (neg2 b87) b102
  have b37 : ¬ v 37 := u4x2 h.g3.c386 (neg2 b30) (neg2 b32) (neg2 b39)
  have b247 : ¬ v 247 := u6x4 (d3092 v h) b33 b128 b198 b201 (neg2 b86)
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  exact u5x5 (d3214 v h) b80 b247 (neg2 b86) (neg2 b51) b29

theorem d3378 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b29 : ¬ v 29 := u3x0 (d3374 v h) b3 (neg2 b1)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b96 : ¬ v 96 := u3x0 (d3346 v h) b29 b3
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b189 : ¬ v 189 := u3x0 h.g8.c1182 (neg2 b140) b3
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b187 : ¬ v 187 := u5x0 (d3376 v h) b201 (neg2 b140) (neg2 b95) b3
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  have b87 : v 87 := u2x1 h.g5.c706 (neg2 b114)
  have b30 : v 30 := u3x2 h.g5.c711 (neg2 b114) (neg2 b86)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b128 : ¬ v 128 := u4x0 (d3129 v h) (neg2 b40) (neg2 b95) (neg2 b76)
  have b100 : ¬ v 100 := u8x0 (d3377 v h) b128 (neg2 b30) (neg2 b87) b201 b29 (neg2 b91) (neg2 b51)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b247 : v 247 := u5x1 (d3214 v h) b80 (neg2 b86) (neg2 b51) b29
  exact u9x9 (d3109 v h) b80 (neg2 b142) (neg2 b30) (neg2 b140) b201 (neg2 b247) (neg2 b95) (neg2 b91) (neg2 b51)

theorem d3379 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 95 ∨ ¬ v 29 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u2x0 (d3378 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b75 : ¬ v 75 := u3x1 h.g4.c509 (neg2 b91) b2
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b154 : ¬ v 154 := u2x1 (d2871 v h) (neg2 b96)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b6 : ¬ v 6 := u4x1 h.g1.c170 (neg2 b3) (neg2 b29) (neg2 b31)
  have b5 : ¬ v 5 := u4x1 h.g0.c65 (neg2 b1) (neg2 b29) (neg2 b31)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b153 : ¬ v 153 := u3x0 h.g6.c960 (neg2 b76) b6
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b54 : ¬ v 54 := u3x1 h.g8.c1169 (neg2 b187) b6
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  exact u2x2 h.g8.c1219 (neg2 b192) b115

theorem d3381 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr z)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b75 : ¬ v 75 := u3x1 h.g4.c509 (neg2 b91) b2
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  exact u2x2 h.g3.c468 (neg2 b61) b75

theorem d3382 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 29 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b36 : ¬ v 36 := u3x2 (d3152 v h) (neg2 b91) (neg2 b60)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b3 : v 3 := u2x0 (d3378 v h) (neg2 b1)
  have b187 : ¬ v 187 := u4x0 (d3379 v h) b95 (neg2 b29) (neg2 b1)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b22 : ¬ v 22 := u5x2 (d2692 v h) (neg2 b96) (neg2 b29) (neg2 b86) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b7 : ¬ v 7 := u4x1 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b32)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b157 : ¬ v 157 := u3x0 h.g7.c983 (neg2 b51) b7
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b207 : ¬ v 207 := u3x0 h.g10.c1388 (neg2 b55) b8
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b57 : ¬ v 57 := u2x1 h.g7.c1044 (neg2 b167)
  have b11 : v 11 := u3x2 h.g7.c1045 (neg2 b167) (neg2 b51)
  have b223 : ¬ v 223 := u2x0 h.g11.c1531 b57
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b189 : ¬ v 189 := u3x0 h.g8.c1186 (neg2 b165) b12
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b178 : ¬ v 178 := u3x0 h.g8.c1130 (neg2 b110) b2
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b225 : ¬ v 225 := u3x0 h.g11.c1548 (neg2 b140) b36
  have b244 : v 244 := u7x1 (d2486 v h) (neg2 b140) b196 b22 b25 (neg2 b85) (neg2 b51)
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b135 : v 135 := u2x1 h.g12.c1734 (neg2 b244)
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  exact u2x2 (d3076 v h) (neg2 b135) b138

theorem d3383 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 187 ∨ ¬ v 29 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b3 : v 3 := u2x0 (d3378 v h) (neg2 b1)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b7 : ¬ v 7 := u4x1 h.g0.c66 (neg2 b1) (neg2 b29) (neg2 b32)
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b157 : ¬ v 157 := u3x0 h.g7.c983 (neg2 b51) b7
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b159 : v 159 := u4x2 (d2468 v h) b158 (neg2 b155) b157
  have b88 : v 88 := u2x1 h.g7.c996 (neg2 b159)
  have b25 : v 25 := u3x2 h.g7.c1000 (neg2 b159) (neg2 b85)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  exact u4x4 h.g3.c373 (neg2 b25) (neg2 b26) (neg2 b46) (neg2 b47)

theorem d3384 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 201 ∨ ¬ v 29 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b3 : v 3 := u2x0 (d3378 v h) (neg2 b1)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b95 : v 95 := u3x0 (d3382 v h) (neg2 b29) (neg2 b1)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b31 : ¬ v 31 := u4x3 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b29)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b214 : ¬ v 214 := u2x0 h.g10.c1444 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g1.c138 (neg2 b6) (neg2 b8) (neg2 b18)
  have b15 : ¬ v 15 := u4x2 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b18)
  have b32 : ¬ v 32 := u4x3 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b29)
  have b25 : ¬ v 25 := u4x3 h.g2.c239 (neg2 b16) (neg2 b18) (neg2 b23)
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  have b124 : ¬ v 124 := u3x0 h.g5.c773 (neg2 b86) b32
  have b155 : ¬ v 155 := u3x1 h.g9.c1320 (neg2 b201) b32
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b179 : ¬ v 179 := u7x3 (d3058 v h) (neg2 b201) b192 b31 b248 (neg2 b86) (neg2 b51)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b215 : ¬ v 215 := u3x0 h.g10.c1462 (neg2 b55) b25
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  exact u12x12 (d3270 v h) (neg2 b105) b215 (neg2 b170) b211 b22 (neg2 b23) (neg2 b78) (neg2 b16) (neg2 b77) b214 b210 b15

theorem d3385 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 29 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b95 : v 95 := u3x0 (d3382 v h) (neg2 b29) (neg2 b1)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b3 : v 3 := u2x0 (d3378 v h) (neg2 b1)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b31 : ¬ v 31 := u4x3 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b29)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b147 : ¬ v 147 := u3x0 h.g6.c921 (neg2 b51) b2
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b187 : ¬ v 187 := u4x1 (d3383 v h) (neg2 b100) (neg2 b29) (neg2 b1)
  have b23 : v 23 := u7x0 (d3362 v h) b187 (neg2 b85) b113 b148 b147 b186
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b188 : v 188 := u6x1 (d3063 v h) b187 b193 (neg2 b95) (neg2 b91) (neg2 b51)
  have b17 : v 17 := u7x4 (d3105 v h) b191 b152 b154 (neg2 b77) b119 b190
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b120 : ¬ v 120 := u3x1 h.g8.c1177 (neg2 b188) b8
  have b24 : ¬ v 24 := u4x3 h.g2.c238 (neg2 b16) (neg2 b17) (neg2 b23)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b178 : ¬ v 178 := u3x0 h.g8.c1130 (neg2 b110) b2
  have b114 : v 114 := u3x1 (d3071 v h) (neg2 b110) b113
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b244 : ¬ v 244 := u3x0 h.g12.c1737 (neg2 b115) b24
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b30 : v 30 := u3x2 h.g5.c711 (neg2 b114) (neg2 b86)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b22 : ¬ v 22 := u4x0 h.g2.c316 (neg2 b23) (neg2 b29) (neg2 b30)
  have b25 : ¬ v 25 := u4x1 h.g2.c323 (neg2 b23) (neg2 b30) (neg2 b32)
  exact u7x7 (d2486 v h) (neg2 b140) b244 b196 b22 b25 (neg2 b85) (neg2 b51)

theorem d3386 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b214 : ¬ v 214 := u2x0 h.g10.c1444 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b3 : v 3 := u2x0 (d3378 v h) (neg2 b1)
  have b95 : v 95 := u3x0 (d3382 v h) (neg2 b29) (neg2 b1)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b31 : ¬ v 31 := u4x3 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b29)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b100 : ¬ v 100 := u3x0 (d3385 v h) (neg2 b29) (neg2 b1)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b201 : ¬ v 201 := u4x1 (d3384 v h) (neg2 b99) (neg2 b29) (neg2 b1)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b4 : ¬ v 4 := u4x0 h.g1.c134 (neg2 b8) (neg2 b16) (neg2 b18)
  have b17 : ¬ v 17 := u4x2 h.g1.c138 (neg2 b6) (neg2 b8) (neg2 b18)
  have b25 : ¬ v 25 := u4x3 h.g2.c239 (neg2 b16) (neg2 b18) (neg2 b23)
  have b32 : ¬ v 32 := u4x3 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b29)
  have b7 : ¬ v 7 := u4x1 h.g0.c3 (neg2 b1) (neg2 b3) (neg2 b8)
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  have b159 : ¬ v 159 := u3x0 h.g7.c1001 (neg2 b86) b32
  have b124 : ¬ v 124 := u3x0 h.g5.c773 (neg2 b86) b32
  have b157 : ¬ v 157 := u3x0 h.g7.c983 (neg2 b51) b7
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b187 : v 187 := u5x1 (d2363 v h) (neg2 b191) b186 (neg2 b95) (neg2 b91)
  have b155 : ¬ v 155 := u4x1 (d2468 v h) b158 b159 b157
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b178 : ¬ v 178 := u6x1 (d3371 v h) (neg2 b125) b128 (neg2 b29) (neg2 b86) (neg2 b1)
  have b215 : ¬ v 215 := u3x0 h.g10.c1462 (neg2 b55) b25
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b217 : ¬ v 217 := u3x0 h.g10.c1473 (neg2 b140) b22
  have b26 : ¬ v 26 := u14x0 (d2438 v h) b207 b211 (neg2 b18) (neg2 b16) (neg2 b24) (neg2 b77) (neg2 b8) (neg2 b23) (neg2 b76) (neg2 b6) (neg2 b140) (neg2 b125) (neg2 b51)
  have b216 : v 216 := u5x3 h.g10.c1442 (neg2 b78) b214 b215 b217
  exact u3x3 h.g10.c1470 (neg2 b216) (neg2 b125) b26

theorem d3387 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 53 ∨ ¬ v 96 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b29 : ¬ v 29 := u2x0 (d3386 v h) (neg2 b1)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b3 : v 3 := u2x0 (d3378 v h) (neg2 b1)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b140 : ¬ v 140 := u3x1 h.g9.c1317 (neg2 b201) b29
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b30 : v 30 := u3x2 h.g12.c1766 (neg2 b247) (neg2 b53)
  have b38 : ¬ v 38 := u4x3 h.g3.c385 (neg2 b30) (neg2 b31) (neg2 b37)
  have b39 : ¬ v 39 := u4x3 h.g3.c386 (neg2 b30) (neg2 b32) (neg2 b37)
  have b16 : ¬ v 16 := u4x0 h.g2.c260 (neg2 b18) (neg2 b30) (neg2 b32)
  have b153 : ¬ v 153 := u3x0 h.g7.c964 (neg2 b80) b38
  have b158 : ¬ v 158 := u3x0 h.g7.c995 (neg2 b80) b39
  have b191 : ¬ v 191 := u3x0 h.g8.c1214 (neg2 b53) b16
  have b193 : ¬ v 193 := u7x0 (d3148 v h) b158 b153 b159 (neg2 b31) (neg2 b96) (neg2 b51)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b5 : v 5 := u3x2 h.g8.c1131 (neg2 b178) (neg2 b115)
  have b118 : v 118 := u3x2 (d3072 v h) (neg2 b115) b119
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  exact u3x3 h.g5.c732 (neg2 b118) (neg2 b76) b6

theorem d3388 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 96 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b199 : ¬ v 199 := u7x0 (d2797 v h) (neg2 b53) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b201 : ¬ v 201 := u4x0 (d3387 v h) (neg2 b53) (neg2 b96) (neg2 b1)
  have b193 : ¬ v 193 := u5x0 (d3319 v h) b201 (neg2 b104) (neg2 b96) b198
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b128 : v 128 := u3x2 (d3074 v h) (neg2 b125) b129
  have b10 : v 10 := u3x2 h.g5.c794 (neg2 b128) (neg2 b76)
  have b6 : ¬ v 6 := u4x0 h.g1.c160 (neg2 b10) (neg2 b24) (neg2 b26)
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b54 : ¬ v 54 := u3x1 h.g8.c1169 (neg2 b187) b6
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d3389 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 96 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b187 : ¬ v 187 := u3x0 (d3388 v h) (neg2 b96) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b29 : ¬ v 29 := u2x0 (d3386 v h) (neg2 b1)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b147 : ¬ v 147 := u3x0 h.g6.c921 (neg2 b51) b2
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b3 : v 3 := u2x0 (d3378 v h) (neg2 b1)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b110 : ¬ v 110 := u3x1 h.g8.c1130 (neg2 b178) b2
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b4 : v 4 := u3x2 h.g6.c929 (neg2 b148) (neg2 b76)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  have b43 : v 43 := u3x2 h.g5.c674 (neg2 b108) (neg2 b81)
  exact u4x4 h.g1.c211 (neg2 b3) (neg2 b4) (neg2 b43) (neg2 b44)

theorem d3390 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 110 ∨ v 193 ∨ v 225 ∨ v 201 ∨ ¬ v 24 ∨ ¬ v 100 ∨ ¬ v 31 ∨ ¬ v 84 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b114 : ¬ v 114 := u3x0 h.g5.c709 (neg2 b84) b16
  have b192 : ¬ v 192 := u3x0 h.g8.c1221 (neg2 b110) b16
  have b113 : v 113 := u3x2 (d3071 v h) (neg2 b110) b114
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b80 : v 80 := u2x1 h.g5.c699 (neg2 b113)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b223 : v 223 := u4x0 (d2472 v h) b225 (neg2 b80) b222
  have b57 : v 57 := u2x1 h.g11.c1531 (neg2 b223)
  have b38 : v 38 := u3x2 h.g11.c1535 (neg2 b223) (neg2 b54)
  have b199 : ¬ v 199 := u7x0 (d2792 v h) (neg2 b57) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b30 : ¬ v 30 := u4x0 h.g3.c385 (neg2 b31) (neg2 b37) (neg2 b38)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  exact u3x3 h.g9.c1311 (neg2 b200) (neg2 b110) b30

theorem d3391 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b29 : ¬ v 29 := u2x0 (d3386 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b36 : ¬ v 36 := u3x2 (d3152 v h) (neg2 b91) (neg2 b60)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b187 : ¬ v 187 := u3x0 (d3388 v h) (neg2 b96) (neg2 b1)
  have b178 : ¬ v 178 := u3x0 (d3389 v h) (neg2 b96) (neg2 b1)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b145 : ¬ v 145 := u3x1 h.g8.c1137 (neg2 b179) b2
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b225 : ¬ v 225 := u3x0 h.g11.c1548 (neg2 b140) b36
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b193 : ¬ v 193 := u5x0 (d3319 v h) b201 (neg2 b104) (neg2 b96) b198
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b16 : v 16 := u10x0 (d3390 v h) (neg2 b110) b193 b225 b201 (neg2 b24) (neg2 b100) (neg2 b31) (neg2 b84) b2
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b200 : ¬ v 200 := u3x0 h.g9.c1311 (neg2 b110) b30
  have b248 : ¬ v 248 := u3x0 h.g12.c1773 (neg2 b110) b30
  have b244 : ¬ v 244 := u3x0 h.g12.c1736 (neg2 b110) b23
  have b113 : v 113 := u3x2 (d3071 v h) (neg2 b110) b114
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b80 : v 80 := u2x1 h.g5.c699 (neg2 b113)
  exact u14x14 (d3260 v h) (neg2 b199) (neg2 b80) b244 b248 b25 b33 (neg2 b24) (neg2 b100) (neg2 b31) b246 b242 b222 b194 (neg2 b104)

theorem d3392 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 201 ∨ ¬ v 53 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3391 v h) (neg2 b1)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b29 : ¬ v 29 := u2x0 (d3386 v h) (neg2 b1)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b140 : ¬ v 140 := u3x1 h.g9.c1317 (neg2 b201) b29
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b78 : ¬ v 78 := u4x0 (d3136 v h) (neg2 b80) (neg2 b95) (neg2 b91)
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x0 (d3378 v h) (neg2 b1)
  have b15 : v 15 := u3x2 h.g5.c671 (neg2 b108) (neg2 b77)
  have b173 : ¬ v 173 := u5x0 (d2996 v h) (neg2 b3) (neg2 b15) (neg2 b76) (neg2 b77)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b33 : v 33 := u7x4 (d3140 v h) (neg2 b201) b113 b30 b29 (neg2 b86) (neg2 b51)
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b74 : v 74 := u2x1 h.g7.c1075 (neg2 b172)
  have b13 : v 13 := u3x2 h.g7.c1077 (neg2 b172) (neg2 b51)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b9 : ¬ v 9 := u4x0 h.g0.c83 (neg2 b13) (neg2 b33) (neg2 b35)
  have b45 : ¬ v 45 := u4x3 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b43)
  have b162 : ¬ v 162 := u3x0 h.g7.c1014 (neg2 b51) b9
  have b81 : ¬ v 81 := u3x1 h.g4.c554 (neg2 b95) b45
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  exact u2x2 h.g7.c1020 (neg2 b163) b81

theorem d3393 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 53 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b3 : v 3 := u2x0 (d3378 v h) (neg2 b1)
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3391 v h) (neg2 b1)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b29 : ¬ v 29 := u2x0 (d3386 v h) (neg2 b1)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b140 : ¬ v 140 := u3x1 h.g9.c1317 (neg2 b201) b29
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b15 : v 15 := u3x2 h.g5.c671 (neg2 b108) (neg2 b77)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b78 : ¬ v 78 := u4x0 (d3136 v h) (neg2 b80) (neg2 b95) (neg2 b91)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b4 : ¬ v 4 := u4x1 h.g1.c127 (neg2 b3) (neg2 b15) (neg2 b16)
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b119 : ¬ v 119 := u5x0 (d2388 v h) (neg2 b85) (neg2 b38) (neg2 b26) (neg2 b104)
  have b30 : v 30 := u4x0 (d3392 v h) (neg2 b201) (neg2 b53) (neg2 b1)
  have b31 : ¬ v 31 := u4x1 h.g3.c385 (neg2 b30) (neg2 b37) (neg2 b38)
  have b39 : ¬ v 39 := u4x3 h.g3.c386 (neg2 b30) (neg2 b32) (neg2 b37)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b87 : ¬ v 87 := u3x1 h.g4.c600 (neg2 b100) b39
  have b191 : v 191 := u7x0 (d3105 v h) b152 b154 (neg2 b77) b17 b119 b190
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  exact u5x5 (d2854 v h) (neg2 b160) (neg2 b209) (neg2 b213) (neg2 b3) (neg2 b15)

theorem d3394 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 249 ∨ ¬ v 100 ∨ v 201 ∨ ¬ v 187 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b197 : ¬ v 197 := u4x2 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b200)
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b196 : ¬ v 196 := u4x1 (d2547 v h) (neg2 b248) (neg2 b200) (neg2 b26)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b138 : v 138 := u2x1 (d3076 v h) (neg2 b135)
  have b35 : v 35 := u3x2 h.g9.c1315 (neg2 b200) (neg2 b135)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b8 : v 8 := u3x2 h.g8.c1170 (neg2 b187) (neg2 b55)
  exact u4x4 h.g1.c186 (neg2 b8) (neg2 b14) (neg2 b32) (neg2 b35)

theorem d3395 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ v 196 ∨ ¬ v 100 ∨ v 201 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b195 : ¬ v 195 := fun z => rejected (Or.inl z)
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  exact u4x4 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197) (neg2 b200)

theorem d3396 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 100 ∨ ¬ v 187 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b201 : ¬ v 201 := u3x0 (d3393 v h) (neg2 b53) (neg2 b1)
  have b3 : v 3 := u2x0 (d3378 v h) (neg2 b1)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3391 v h) (neg2 b1)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b29 : ¬ v 29 := u2x0 (d3386 v h) (neg2 b1)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b123 : ¬ v 123 := u3x0 h.g5.c764 (neg2 b77) b18
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b195 : v 195 := u5x0 (d3395 v h) b196 (neg2 b100) b201 b2
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b23 : v 23 := u3x2 h.g9.c1259 (neg2 b195) (neg2 b53)
  have b8 : v 8 := u3x2 h.g8.c1170 (neg2 b187) (neg2 b55)
  have b191 : ¬ v 191 := u3x0 h.g8.c1215 (neg2 b55) b18
  have b19 : ¬ v 19 := u4x1 h.g2.c240 (neg2 b16) (neg2 b23) (neg2 b26)
  have b31 : ¬ v 31 := u4x2 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b32)
  have b15 : v 15 := u12x9 (d3269 v h) b29 (neg2 b91) b31 (neg2 b16) (neg2 b95) b152 (neg2 b51) b19 (neg2 b86) (neg2 b6) (neg2 b3)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  exact u7x7 (d3105 v h) b191 b152 b154 (neg2 b77) b17 b119 b190

theorem d3397 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 187 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b201 : ¬ v 201 := u3x0 (d3393 v h) (neg2 b53) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3391 v h) (neg2 b1)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b29 : ¬ v 29 := u2x0 (d3386 v h) (neg2 b1)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u4x0 (d3396 v h) (neg2 b100) (neg2 b187) (neg2 b1)
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b249 : v 249 := u6x1 (d3394 v h) b30 (neg2 b100) b201 (neg2 b187) b2
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b140 : ¬ v 140 := u3x1 h.g12.c1779 (neg2 b249) b29
  have b105 : ¬ v 105 := u3x1 h.g9.c1310 (neg2 b200) b29
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  exact u4x4 h.g7.c1106 b176 b177 b178 b179

theorem d3398 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b3 : v 3 := u2x0 (d3378 v h) (neg2 b1)
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3391 v h) (neg2 b1)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b29 : ¬ v 29 := u2x0 (d3386 v h) (neg2 b1)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b201 : ¬ v 201 := u3x0 (d3393 v h) (neg2 b53) (neg2 b1)
  have b100 : ¬ v 100 := u3x0 (d3397 v h) (neg2 b187) (neg2 b1)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b15 : ¬ v 15 := u4x2 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b18)
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b247 : v 247 := u5x1 (d3214 v h) b80 (neg2 b86) (neg2 b51) b29
  have b33 : v 33 := u6x0 (d3092 v h) b128 b198 b201 (neg2 b247) (neg2 b86)
  have b30 : v 30 := u3x2 h.g12.c1766 (neg2 b247) (neg2 b53)
  have b19 : ¬ v 19 := u4x1 h.g2.c261 (neg2 b16) (neg2 b30) (neg2 b33)
  have b31 : ¬ v 31 := u4x3 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30)
  exact u12x12 (d3269 v h) b29 (neg2 b91) b31 (neg2 b16) (neg2 b95) b152 (neg2 b51) b19 (neg2 b86) b15 (neg2 b6) (neg2 b3)

theorem d3399 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b187 : ¬ v 187 := u2x0 (d3398 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3391 v h) (neg2 b1)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b29 : ¬ v 29 := u2x0 (d3386 v h) (neg2 b1)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b3 : v 3 := u2x0 (d3378 v h) (neg2 b1)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b140 : ¬ v 140 := u3x1 h.g9.c1317 (neg2 b201) b29
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b110 : ¬ v 110 := u3x1 h.g8.c1130 (neg2 b178) b2
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b15 : v 15 := u3x2 h.g5.c671 (neg2 b108) (neg2 b77)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b193 : v 193 := u6x2 (d3063 v h) b187 b188 (neg2 b95) (neg2 b91) (neg2 b51)
  have b10 : v 10 := u3x2 h.g8.c1185 (neg2 b189) (neg2 b160)
  have b19 : v 19 := u3x2 h.g9.c1230 (neg2 b193) (neg2 b160)
  exact u4x4 h.g1.c130 (neg2 b3) (neg2 b10) (neg2 b15) (neg2 b19)

theorem d3400 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ ¬ v 100 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3391 v h) (neg2 b1)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b147 : ¬ v 147 := u3x0 h.g6.c921 (neg2 b51) b2
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b187 : ¬ v 187 := u2x0 (d3398 v h) (neg2 b1)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b23 : v 23 := u7x0 (d3362 v h) b187 (neg2 b85) b113 b148 b147 b186
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : ¬ v 19 := u4x1 h.g2.c240 (neg2 b16) (neg2 b23) (neg2 b26)
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b201 : ¬ v 201 := u2x0 (d3399 v h) (neg2 b1)
  have b29 : ¬ v 29 := u2x0 (d3386 v h) (neg2 b1)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b87 : v 87 := u2x1 h.g5.c706 (neg2 b114)
  have b30 : v 30 := u3x2 h.g5.c711 (neg2 b114) (neg2 b86)
  exact u8x8 (d3377 v h) (neg2 b100) b128 (neg2 b30) (neg2 b87) b201 b29 (neg2 b91) (neg2 b51)

theorem d3401 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b187 : ¬ v 187 := u2x0 (d3398 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b3 : v 3 := u2x0 (d3378 v h) (neg2 b1)
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3391 v h) (neg2 b1)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b147 : ¬ v 147 := u3x0 h.g6.c921 (neg2 b51) b2
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b23 : v 23 := u7x0 (d3362 v h) b187 (neg2 b85) b113 b148 b147 b186
  have b114 : ¬ v 114 := u3x0 (d3400 v h) (neg2 b100) (neg2 b1)
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b193 : v 193 := u6x2 (d3063 v h) b187 b188 (neg2 b95) (neg2 b91) (neg2 b51)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b149 : v 149 := u4x2 (d2466 v h) b148 (neg2 b145) b147
  have b154 : v 154 := u4x1 (d2467 v h) b152 (neg2 b150) b153
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b24 : v 24 := u3x0 (d2370 v h) (neg2 b154) (neg2 b95)
  have b31 : v 31 := u3x2 h.g7.c970 (neg2 b154) (neg2 b86)
  exact u4x4 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d3402 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected z)
  have b2 : ¬ v 2 := u2x0 (d3349 v h) (neg2 b1)
  have b3 : v 3 := u2x0 (d3378 v h) (neg2 b1)
  have b60 : v 60 := u2x0 (d3381 v h) b2
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b98 : ¬ v 98 := u2x0 (d2650 v h) (neg2 b51)
  have b90 : ¬ v 90 := u3x0 h.g4.c502 (neg2 b51) b2
  have b102 : ¬ v 102 := u2x0 (d2210 v h) b98
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b29 : ¬ v 29 := u2x0 (d3386 v h) (neg2 b1)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b96 : ¬ v 96 := u2x0 (d3391 v h) (neg2 b1)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b100 : ¬ v 100 := u2x0 (d3401 v h) (neg2 b1)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b247 : v 247 := u5x1 (d3214 v h) b80 (neg2 b86) (neg2 b51) b29
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b145 : ¬ v 145 := u3x1 h.g8.c1137 (neg2 b179) b2
  have b31 : v 31 := u11x4 (d3251 v h) b80 (neg2 b179) b29 b153 (neg2 b60) (neg2 b95) (neg2 b51) (neg2 b86) (neg2 b6) (neg2 b3)
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b30 : ¬ v 30 := u4x2 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b31)
  exact u6x6 (d3069 v h) b30 b189 (neg2 b247) b113 (neg2 b86) b186

theorem d3403 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 192 ∨ v 158 ∨ v 191 ∨ v 153 ∨ v 159 ∨ ¬ v 31 ∨ ¬ v 96 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b193 : ¬ v 193 := u7x0 (d3148 v h) b158 b153 b159 (neg2 b31) (neg2 b96) (neg2 b51)
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d3404 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 143 ∨ v 192 ∨ v 191 ∨ v 15 ∨ v 144 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b193 : ¬ v 193 := u3x0 h.g9.c1227 (neg2 b140) b15
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b190 : v 190 := u4x0 h.g8.c1196 b191 b192 b193
  have b74 : v 74 := u2x1 h.g6.c888 (neg2 b142)
  exact u2x2 h.g8.c1204 (neg2 b190) (neg2 b74)

theorem d3405 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 4 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b10 : v 10 := u3x2 h.g7.c1022 (neg2 b163) (neg2 b76)
  have b9 : v 9 := u3x2 h.g7.c1021 (neg2 b163) (neg2 b75)
  exact u4x4 h.g0.c9 (neg2 b2) (neg2 b9) (neg2 b4) (neg2 b10)

theorem d3406 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 179 ∨ v 178 ∨ ¬ v 75 ∨ v 192 ∨ v 206 ∨ v 134 ∨ v 191 ∨ v 169 ∨ v 6 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b176 : ¬ v 176 := u2x0 h.g7.c1114 (neg2 b74)
  have b190 : ¬ v 190 := u2x0 h.g8.c1204 (neg2 b74)
  have b202 : ¬ v 202 := u2x0 h.g9.c1339 (neg2 b74)
  have b177 : v 177 := u4x1 h.g7.c1106 b176 b178 b179
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b52 : v 52 := u2x1 h.g8.c1121 (neg2 b177)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b209 : ¬ v 209 := u3x0 h.g10.c1401 (neg2 b150) b6
  have b57 : ¬ v 57 := u6x0 (d2525 v h) b203 b134 b169 b202 (neg2 b75)
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  exact u2x2 h.g10.c1383 (neg2 b207) b57

theorem d3407 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 29 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b154 : ¬ v 154 := u2x1 (d2871 v h) (neg2 b96)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b3 : v 3 := u3x2 (d3353 v h) (neg2 b96) (neg2 b29)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b6 : ¬ v 6 := u4x1 h.g1.c170 (neg2 b3) (neg2 b29) (neg2 b31)
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b153 : ¬ v 153 := u3x0 h.g6.c960 (neg2 b76) b6
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b54 : ¬ v 54 := u3x1 h.g8.c1169 (neg2 b187) b6
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b181 : v 181 := u2x0 h.g8.c1188 b54
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b206 : ¬ v 206 := u3x0 h.g10.c1379 (neg2 b181) b6
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b4 : v 4 := u7x6 (d3328 v h) (neg2 b187) b192 b208 b169 (neg2 b76) b6
  have b51 : ¬ v 51 := u8x0 (d3403 v h) b192 b158 b191 b153 b159 (neg2 b31) (neg2 b96)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b178 : ¬ v 178 := u4x2 h.g13.c1879 (neg2 b61) (neg2 b91) (neg2 b187)
  have b179 : ¬ v 179 := u4x2 h.g13.c1880 (neg2 b61) (neg2 b91) (neg2 b187)
  have b74 : ¬ v 74 := u11x0 (d3406 v h) b179 b178 (neg2 b75) b192 b206 b134 b191 b169 b6 (neg2 b76)
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b190 : v 190 := u4x0 h.g8.c1196 b191 b192 b193
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b175 : ¬ v 175 := u3x1 h.g8.c1205 (neg2 b190) b15
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b176 : ¬ v 176 := u2x0 h.g7.c1107 b175
  have b12 : v 12 := u3x2 h.g8.c1172 (neg2 b187) (neg2 b57)
  have b177 : v 177 := u4x1 h.g7.c1106 b176 b178 b179
  have b11 : ¬ v 11 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b12)
  exact u3x3 h.g8.c1127 (neg2 b177) (neg2 b57) b11

theorem d3408 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 160 ∨ ¬ v 100 ∨ v 3 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b22 : v 22 := u3x2 h.g6.c907 (neg2 b144) (neg2 b85)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  have b43 : ¬ v 43 := u4x2 h.g3.c361 (neg2 b22) (neg2 b26) (neg2 b47)
  have b7 : ¬ v 7 := u4x0 h.g1.c121 (neg2 b9) (neg2 b46) (neg2 b47)
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b155 : ¬ v 155 := u3x1 h.g8.c1139 (neg2 b179) b7
  have b162 : ¬ v 162 := u2x0 h.g7.c1012 b74
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b8 : v 8 := u5x0 (d3356 v h) (neg2 b187) b197 b124 b3
  have b10 : v 10 := u3x2 h.g7.c1022 (neg2 b163) (neg2 b76)
  exact u4x4 h.g2.c226 (neg2 b8) (neg2 b10) (neg2 b46) (neg2 b47)

theorem d3409 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 100 ∨ v 3 ∨ ¬ v 29 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b52 : ¬ v 52 := u3x1 h.g8.c1168 (neg2 b187) b3
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b201 : v 201 := u5x1 (d3361 v h) (neg2 b187) (neg2 b100) (neg2 b29) b3
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b179 : ¬ v 179 := u5x0 (d3408 v h) (neg2 b160) (neg2 b100) b3 (neg2 b187)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b188 : ¬ v 188 := u3x0 h.g8.c1175 (neg2 b105) b3
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3407 v h) (neg2 b29) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b190 : ¬ v 190 := u4x3 h.g13.c1996 (neg2 b91) (neg2 b95) (neg2 b187)
  have b148 : ¬ v 148 := u3x0 (d2931 v h) (neg2 b91) (neg2 b95)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b8 : ¬ v 8 := u4x1 h.g1.c180 (neg2 b6) (neg2 b31) (neg2 b32)
  have b24 : ¬ v 24 := u4x1 h.g2.c317 (neg2 b22) (neg2 b29) (neg2 b31)
  have b38 : ¬ v 38 := u4x2 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b39)
  have b197 : v 197 := u5x2 (d3356 v h) b8 (neg2 b187) b124 b3
  have b119 : ¬ v 119 := u3x0 h.g5.c741 (neg2 b85) b24
  have b80 : ¬ v 80 := u3x1 h.g4.c553 (neg2 b95) b38
  have b193 : ¬ v 193 := u11x0 (d3115 v h) b38 (neg2 b31) (neg2 b40) (neg2 b87) b188 (neg2 b201) (neg2 b16) b148 b153 (neg2 b51)
  have b245 : ¬ v 245 := u4x0 (d2617 v h) (neg2 b201) (neg2 b32) (neg2 b197)
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  exact u3x3 h.g12.c1730 (neg2 b243) (neg2 b54) b24

theorem d3410 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 31 ∨ v 249 ∨ ¬ v 105 ∨ v 246 ∨ ¬ v 16 ∨ ¬ v 29 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b15 : v 15 := u3x2 h.g8.c1220 (neg2 b192) (neg2 b105)
  have b248 : ¬ v 248 := u3x0 h.g12.c1774 (neg2 b115) b31
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  exact u3x3 h.g12.c1766 (neg2 b247) (neg2 b53) b30

theorem d3411 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 3 ∨ ¬ v 29 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b52 : ¬ v 52 := u3x1 h.g8.c1168 (neg2 b187) b3
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3407 v h) (neg2 b29) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b190 : ¬ v 190 := u4x3 h.g13.c1996 (neg2 b91) (neg2 b95) (neg2 b187)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b129 : ¬ v 129 := u3x0 (d3336 v h) (neg2 b100) b3
  have b201 : v 201 := u5x1 (d3361 v h) (neg2 b187) (neg2 b100) (neg2 b29) b3
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b179 : ¬ v 179 := u5x0 (d3408 v h) (neg2 b160) (neg2 b100) b3 (neg2 b187)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b33 : ¬ v 33 := u4x3 h.g2.c319 (neg2 b22) (neg2 b26) (neg2 b29)
  have b88 : ¬ v 88 := u4x0 (d2397 v h) (neg2 b39) (neg2 b40) (neg2 b100)
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b31 : ¬ v 31 := u5x0 (d3409 v h) (neg2 b100) b3 (neg2 b29) (neg2 b187)
  have b150 : ¬ v 150 := u3x1 h.g9.c1319 (neg2 b201) b31
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b192 : ¬ v 192 := u8x0 (d3410 v h) b31 b249 (neg2 b105) b246 (neg2 b16) (neg2 b29) (neg2 b53)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b138 : v 138 := u2x1 (d3076 v h) (neg2 b135)
  have b80 : v 80 := u2x1 h.g6.c855 (neg2 b138)
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b21 : v 21 := u3x2 h.g6.c858 (neg2 b138) (neg2 b77)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b4 : ¬ v 4 := u4x0 h.g1.c137 (neg2 b14) (neg2 b16) (neg2 b21)
  have b8 : ¬ v 8 := u4x1 h.g1.c201 (neg2 b6) (neg2 b38) (neg2 b39)
  have b10 : ¬ v 10 := u4x1 h.g1.c202 (neg2 b6) (neg2 b38) (neg2 b40)
  have b23 : ¬ v 23 := u4x0 h.g3.c345 (neg2 b26) (neg2 b37) (neg2 b40)
  have b114 : v 114 := u10x5 (d3234 v h) b208 b129 b4 b169 b149 b8 (neg2 b76) b164 b10
  exact u3x3 h.g5.c710 (neg2 b114) (neg2 b85) b23

theorem d3412 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 207 ∨ v 36 ∨ v 3 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b209 : ¬ v 209 := u3x0 h.g10.c1399 (neg2 b140) b3
  have b144 : v 144 := u4x2 (d2465 v h) (neg2 b140) b143 b142
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b87 : ¬ v 87 := u3x1 h.g6.c909 (neg2 b144) b36
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  exact u2x2 (d3075 v h) b134 (neg2 b130)

theorem d3413 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 10 ∨ ¬ v 160 ∨ v 248 ∨ ¬ v 24 ∨ ¬ v 23 ∨ v 246 ∨ ¬ v 6 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b30 : ¬ v 30 := u4x2 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b31)
  have b33 : ¬ v 33 := u4x3 h.g1.c181 (neg2 b6) (neg2 b10) (neg2 b31)
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  exact u5x5 h.g12.c1748 (neg2 b86) b246 b247 b248 b249

theorem d3414 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 209 ∨ ¬ v 87 ∨ v 248 ∨ v 118 ∨ ¬ v 24 ∨ ¬ v 99 ∨ v 3 ∨ v 190 ∨ ¬ v 6 ∨ ¬ v 77 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b19 : ¬ v 19 := u6x0 (d3365 v h) (neg2 b53) (neg2 b160) (neg2 b99) (neg2 b77) b3
  have b193 : ¬ v 193 := u3x0 h.g9.c1230 (neg2 b160) b19
  have b10 : v 10 := u3x2 h.g10.c1403 (neg2 b209) (neg2 b160)
  have b34 : v 34 := u3x2 h.g9.c1321 (neg2 b201) (neg2 b165)
  have b38 : ¬ v 38 := u4x2 h.g1.c202 (neg2 b6) (neg2 b10) (neg2 b40)
  have b31 : ¬ v 31 := u9x0 (d3413 v h) (neg2 b10) (neg2 b160) b248 (neg2 b24) (neg2 b23) b246 (neg2 b6) (neg2 b53)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b251 : ¬ v 251 := u3x0 h.g12.c1804 (neg2 b54) b38
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b33 : v 33 := u3x2 h.g12.c1783 (neg2 b249) (neg2 b160)
  have b41 : v 41 := u3x2 h.g12.c1822 (neg2 b253) (neg2 b165)
  exact u4x4 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b40) (neg2 b41)

theorem d3415 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 201 ∨ ¬ v 165 ∨ ¬ v 87 ∨ ¬ v 178 ∨ v 248 ∨ v 128 ∨ ¬ v 51 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b34 : v 34 := u3x2 h.g12.c1784 (neg2 b249) (neg2 b165)
  have b129 : v 129 := u3x1 (d3074 v h) (neg2 b125) b128
  have b9 : v 9 := u3x2 h.g8.c1133 (neg2 b178) (neg2 b125)
  have b33 : v 33 := u3x2 h.g6.c804 (neg2 b129) (neg2 b86)
  have b11 : ¬ v 11 := u4x1 h.g0.c82 (neg2 b9) (neg2 b33) (neg2 b34)
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b40)
  have b167 : ¬ v 167 := u3x0 h.g7.c1045 (neg2 b51) b11
  have b169 : ¬ v 169 := u3x0 h.g7.c1065 (neg2 b87) b41
  exact u3x3 (d2470 v h) b169 (neg2 b165) b167

theorem d3416 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 212 ∨ v 31 ∨ ¬ v 209 ∨ v 248 ∨ v 17 ∨ ¬ v 8 ∨ ¬ v 18 ∨ v 246 ∨ v 210 ∨ ¬ v 77 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b21 : v 21 := u3x2 h.g10.c1441 (neg2 b213) (neg2 b170)
  have b14 : v 14 := u3x2 h.g10.c1404 (neg2 b209) (neg2 b170)
  exact u4x4 h.g1.c144 (neg2 b8) (neg2 b14) (neg2 b18) (neg2 b21)

theorem d3417 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 29 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3407 v h) (neg2 b29) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b190 : ¬ v 190 := u4x3 h.g13.c1996 (neg2 b91) (neg2 b95) (neg2 b187)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b52 : ¬ v 52 := u3x1 h.g8.c1168 (neg2 b187) b3
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : ¬ v 36 := u3x2 (d3152 v h) (neg2 b91) (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b100 : ¬ v 100 := u4x0 (d3411 v h) b3 (neg2 b29) (neg2 b187)
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b4 : ¬ v 4 := u4x0 h.g1.c134 (neg2 b8) (neg2 b16) (neg2 b18)
  have b17 : ¬ v 17 := u4x2 h.g1.c138 (neg2 b6) (neg2 b8) (neg2 b18)
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b140 : ¬ v 140 := u5x0 (d3412 v h) b207 b36 b3 (neg2 b76)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b109 : v 109 := u3x1 (d3070 v h) (neg2 b105) b108
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b201 : ¬ v 201 := u12x0 (d3414 v h) (neg2 b209) (neg2 b87) b248 b118 (neg2 b24) (neg2 b99) b3 b190 (neg2 b6) (neg2 b77) (neg2 b53)
  have b30 : v 30 := u9x0 (d3415 v h) b201 (neg2 b165) (neg2 b87) (neg2 b178) b248 b128 (neg2 b51) (neg2 b53)
  have b15 : ¬ v 15 := u4x0 h.g2.c253 (neg2 b16) (neg2 b29) (neg2 b30)
  have b22 : ¬ v 22 := u4x0 h.g2.c316 (neg2 b23) (neg2 b29) (neg2 b30)
  have b31 : ¬ v 31 := u4x3 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b54 : ¬ v 54 := u12x0 (d3416 v h) b212 b31 (neg2 b209) b248 b17 (neg2 b8) (neg2 b18) b246 b210 (neg2 b77) (neg2 b86)
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b195 : ¬ v 195 := u4x3 h.g13.c2090 (neg2 b95) (neg2 b99) (neg2 b193)
  have b20 : v 20 := u3x2 h.g9.c1231 (neg2 b193) (neg2 b165)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b27 : ¬ v 27 := u4x3 h.g2.c241 (neg2 b16) (neg2 b20) (neg2 b23)
  exact u3x3 h.g9.c1276 (neg2 b197) (neg2 b165) b27

theorem d3418 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 155 ∨ v 142 ∨ ¬ v 160 ∨ v 186 ∨ v 158 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 100 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 95 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b60 : v 60 := u6x0 (d2627 v h) (neg2 b29) (neg2 b179) (neg2 b32) (neg2 b155) b186
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b7 : v 7 := u3x2 h.g8.c1139 (neg2 b179) (neg2 b155)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b7) (neg2 b9) (neg2 b26)
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b157 : v 157 := u4x3 (d2468 v h) b158 (neg2 b155) b159
  have b74 : v 74 := u2x1 h.g7.c981 (neg2 b157)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b45 : ¬ v 45 := u4x3 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b43)
  have b81 : ¬ v 81 := u3x1 h.g4.c554 (neg2 b95) b45
  have b88 : ¬ v 88 := u3x1 h.g4.c601 (neg2 b100) b46
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  exact u4x4 (d2465 v h) (neg2 b140) b143 b144 b142

theorem d3419 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 105 ∨ v 119 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b15 : v 15 := u3x2 h.g8.c1220 (neg2 b192) (neg2 b105)
  have b118 : v 118 := u3x2 (d3072 v h) (neg2 b115) b119
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  exact u3x3 h.g5.c733 (neg2 b118) (neg2 b77) b17

theorem d3421 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 191 ∨ ¬ v 16 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b191 : v 191 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b4 : v 4 := u3x2 h.g10.c1386 (neg2 b207) (neg2 b53)
  have b12 : v 12 := u3x2 h.g8.c1172 (neg2 b187) (neg2 b57)
  have b20 : v 20 := u3x2 h.g8.c1217 (neg2 b191) (neg2 b57)
  exact u4x4 h.g1.c136 (neg2 b4) (neg2 b12) (neg2 b16) (neg2 b20)

theorem d3422 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 201 ∨ ¬ v 100 ∨ ¬ v 29 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3407 v h) (neg2 b29) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b3 : v 3 := u3x0 (d3417 v h) (neg2 b29) (neg2 b187)
  have b31 : ¬ v 31 := u4x3 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b29)
  have b150 : ¬ v 150 := u3x1 h.g9.c1319 (neg2 b201) b31
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  have b186 : ¬ v 186 := u3x0 h.g8.c1162 (neg2 b182) b8
  have b206 : ¬ v 206 := u3x0 h.g10.c1380 (neg2 b182) b8
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b190 : ¬ v 190 := u4x3 h.g13.c1996 (neg2 b91) (neg2 b95) (neg2 b187)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b209 : ¬ v 209 := u3x0 h.g10.c1402 (neg2 b155) b8
  have b179 : ¬ v 179 := u13x0 (d3418 v h) (neg2 b155) b142 (neg2 b160) b186 b158 (neg2 b26) (neg2 b32) (neg2 b100) (neg2 b3) (neg2 b6) (neg2 b95) (neg2 b29)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b192 : ¬ v 192 := u6x0 (d3419 v h) (neg2 b105) b119 (neg2 b3) (neg2 b6) (neg2 b77)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b207 : ¬ v 207 := u4x0 (d3421 v h) (neg2 b191) (neg2 b16) (neg2 b187)
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b11 : v 11 := u3x2 h.g8.c1134 (neg2 b178) (neg2 b130)
  have b34 : v 34 := u3x2 h.g6.c836 (neg2 b134) (neg2 b86)
  have b27 : v 27 := u3x2 h.g6.c835 (neg2 b134) (neg2 b85)
  have b7 : ¬ v 7 := u4x0 h.g0.c80 (neg2 b11) (neg2 b32) (neg2 b34)
  have b25 : ¬ v 25 := u4x0 h.g3.c332 (neg2 b27) (neg2 b32) (neg2 b34)
  have b157 : ¬ v 157 := u3x0 h.g7.c983 (neg2 b51) b7
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  exact u4x4 (d2468 v h) b158 (neg2 b155) b159 b157

theorem d3423 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 15 ∨ ¬ v 160 ∨ v 196 ∨ v 195 ∨ v 8 ∨ v 164 ∨ ¬ v 3 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b155 : ¬ v 155 := u3x1 h.g10.c1402 (neg2 b209) b8
  have b10 : v 10 := u3x2 h.g10.c1403 (neg2 b209) (neg2 b160)
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b19 : ¬ v 19 := u4x3 h.g1.c130 (neg2 b3) (neg2 b10) (neg2 b15)
  have b194 : v 194 := u4x0 h.g9.c1241 b195 b196 b197
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  have b74 : ¬ v 74 := u2x1 h.g9.c1249 (neg2 b194)
  have b162 : v 162 := u4x1 (d2469 v h) (neg2 b160) b163 b164
  exact u2x2 h.g7.c1012 (neg2 b162) b74

theorem d3424 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 100 ∨ ¬ v 29 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u3x0 (d3417 v h) (neg2 b29) (neg2 b187)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  have b206 : ¬ v 206 := u3x0 h.g10.c1380 (neg2 b182) b8
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3407 v h) (neg2 b29) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b31 : ¬ v 31 := u4x3 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b29)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b190 : ¬ v 190 := u4x3 h.g13.c1996 (neg2 b91) (neg2 b95) (neg2 b187)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b150 : ¬ v 150 := u3x1 h.g9.c1319 (neg2 b201) b31
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b51 : ¬ v 51 := u5x0 (d3422 v h) (neg2 b201) (neg2 b100) (neg2 b29) (neg2 b187)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b4 : ¬ v 4 := u5x3 (d2504 v h) (neg2 b95) (neg2 b2) (neg2 b75) (neg2 b76)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b209 : ¬ v 209 := u9x0 (d3423 v h) (neg2 b15) (neg2 b160) b196 b195 b8 b164 (neg2 b3) (neg2 b77)
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b34 : v 34 := u3x2 h.g6.c836 (neg2 b134) (neg2 b86)
  have b27 : v 27 := u3x2 h.g6.c835 (neg2 b134) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g3.c334 (neg2 b26) (neg2 b27) (neg2 b34)
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b246 : v 246 := u5x1 h.g12.c1748 (neg2 b86) b247 b248 b249
  have b74 : ¬ v 74 := u2x1 h.g12.c1756 (neg2 b246)
  have b183 : ¬ v 183 := u3x1 h.g12.c1761 (neg2 b246) b33
  have b162 : ¬ v 162 := u2x0 h.g7.c1012 b74
  have b56 : v 56 := u2x1 h.g9.c1278 b183
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b19 : v 19 := u3x2 h.g8.c1216 (neg2 b191) (neg2 b56)
  have b9 : v 9 := u3x2 h.g7.c1021 (neg2 b163) (neg2 b75)
  exact u4x4 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b16) (neg2 b19)

theorem d3425 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 201 ∨ v 196 ∨ v 195 ∨ ¬ v 100 ∨ ¬ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  exact u4x4 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197) (neg2 b200)

theorem d3426 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ v 248 ∨ v 247 ∨ v 17 ∨ v 31 ∨ v 190 ∨ ¬ v 77 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b191 : ¬ v 191 := fun z => rejected (Or.inl z)
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b152 : v 152 := u7x1 (d3105 v h) b191 b154 (neg2 b77) b17 b119 b190
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b249 : ¬ v 249 := u3x0 h.g12.c1781 (neg2 b150) b31
  have b246 : ¬ v 246 := u2x0 h.g12.c1756 (neg2 b74)
  exact u5x5 h.g12.c1748 (neg2 b86) b246 b247 b248 b249

theorem d3427 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 188 ∨ v 244 ∨ v 149 ∨ v 207 ∨ v 173 ∨ v 4 ∨ v 196 ∨ v 195 ∨ ¬ v 182 ∨ v 8 ∨ ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 29 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b182 : v 182 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b186 : ¬ v 186 := u3x0 h.g8.c1162 (neg2 b182) b8
  have b206 : ¬ v 206 := u3x0 h.g10.c1380 (neg2 b182) b8
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b155 : ¬ v 155 := u3x1 h.g10.c1402 (neg2 b209) b8
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b194 : v 194 := u4x0 h.g9.c1241 b195 b196 b197
  have b74 : ¬ v 74 := u2x1 h.g9.c1249 (neg2 b194)
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b169 : v 169 := u9x4 (d3232 v h) b74 b186 b208 b188 b149 b8 (neg2 b76) b4
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b34 : v 34 := u3x2 h.g7.c1064 (neg2 b169) (neg2 b86)
  have b27 : v 27 := u3x2 h.g7.c1063 (neg2 b169) (neg2 b85)
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b25 : ¬ v 25 := u4x0 h.g3.c332 (neg2 b27) (neg2 b32) (neg2 b34)
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b27) (neg2 b29) (neg2 b34)
  have b242 : ¬ v 242 := u3x0 h.g12.c1723 (neg2 b182) b25
  have b175 : ¬ v 175 := u3x1 h.g9.c1250 (neg2 b194) b22
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b52 : v 52 := u2x1 h.g7.c1098 b175
  exact u3x3 h.g12.c1728 (neg2 b243) (neg2 b52) b22

theorem d3428 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 29 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u3x0 (d3417 v h) (neg2 b29) (neg2 b187)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3407 v h) (neg2 b29) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b201 : ¬ v 201 := u4x0 (d3424 v h) (neg2 b100) (neg2 b29) (neg2 b187)
  have b2 : v 2 := u5x4 (d3395 v h) b195 b196 (neg2 b100) b201
  have b51 : ¬ v 51 := u6x0 (d3425 v h) b201 b196 b195 (neg2 b100) (neg2 b104)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b4 : ¬ v 4 := u5x3 (d2504 v h) (neg2 b95) (neg2 b2) (neg2 b75) (neg2 b76)
  have b173 : ¬ v 173 := u5x0 (d2996 v h) (neg2 b3) (neg2 b15) (neg2 b76) (neg2 b77)
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b208 : v 208 := u15x0 (d3427 v h) b188 b244 b149 b207 b173 b4 b196 b195 (neg2 b182) b8 (neg2 b32) (neg2 b85) (neg2 b29) (neg2 b91)
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b87 : v 87 := u2x1 h.g6.c831 (neg2 b134)
  have b34 : v 34 := u3x2 h.g6.c836 (neg2 b134) (neg2 b86)
  have b27 : v 27 := u3x2 h.g6.c835 (neg2 b134) (neg2 b85)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b33 : ¬ v 33 := u4x2 h.g3.c334 (neg2 b26) (neg2 b27) (neg2 b34)
  have b128 : ¬ v 128 := u4x0 (d3129 v h) (neg2 b40) (neg2 b95) (neg2 b76)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b198 : v 198 := u4x0 h.g9.c1286 b199 b200 b201
  have b183 : v 183 := u2x1 h.g9.c1287 (neg2 b198)
  have b74 : ¬ v 74 := u2x1 h.g9.c1294 (neg2 b198)
  have b246 : ¬ v 246 := u3x0 h.g12.c1761 (neg2 b183) b33
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  exact u2x2 h.g12.c1778 (neg2 b249) b170

theorem d3429 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 248 ∨ v 196 ∨ v 192 ∨ v 22 ∨ v 25 ∨ v 15 ∨ v 17 ∨ v 32 ∨ ¬ v 23 ∨ v 194 ∨ ¬ v 78 ∨ ¬ v 51 ∨ v 31 ∨ ¬ v 16 ∨ v 190 ∨ ¬ v 77 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b214 : ¬ v 214 := u2x0 h.g10.c1444 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b150 : ¬ v 150 := u3x1 h.g9.c1319 (neg2 b201) b31
  have b155 : ¬ v 155 := u3x1 h.g9.c1320 (neg2 b201) b32
  have b179 : ¬ v 179 := u7x3 (d3058 v h) (neg2 b201) b192 b31 b248 (neg2 b86) (neg2 b51)
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b215 : ¬ v 215 := u3x0 h.g10.c1462 (neg2 b55) b25
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b170 : ¬ v 170 := u12x2 (d3270 v h) (neg2 b105) b215 b211 b22 (neg2 b23) (neg2 b78) (neg2 b16) (neg2 b77) b214 b210 b15
  exact u2x2 h.g12.c1778 (neg2 b249) b170

theorem d3430 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ v 196 ∨ v 192 ∨ v 159 ∨ v 194 ∨ ¬ v 8 ∨ ¬ v 51 ∨ ¬ v 99 ∨ v 119 ∨ v 154 ∨ v 190 ∨ ¬ v 6 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b191 : ¬ v 191 := fun z => rejected (Or.inl z)
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b17 : ¬ v 17 := u4x2 h.g1.c138 (neg2 b6) (neg2 b8) (neg2 b18)
  have b158 : ¬ v 158 := u3x0 (d3168 v h) (neg2 b95) (neg2 b99)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b152 : v 152 := u7x1 (d3105 v h) b191 b154 (neg2 b77) b17 b119 b190
  have b195 : ¬ v 195 := u4x3 h.g13.c2090 (neg2 b95) (neg2 b99) (neg2 b193)
  have b5 : v 5 := u3x2 h.g6.c952 (neg2 b152) (neg2 b51)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b7 : ¬ v 7 := u4x1 h.g0.c12 (neg2 b5) (neg2 b6) (neg2 b8)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b157 : ¬ v 157 := u3x0 h.g7.c983 (neg2 b51) b7
  exact u4x4 (d2468 v h) b158 (neg2 b155) b159 b157

theorem d3431 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b96 : ¬ v 96 := u3x0 (d3407 v h) (neg2 b29) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b190 : ¬ v 190 := u4x3 h.g13.c1996 (neg2 b91) (neg2 b95) (neg2 b187)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b3 : v 3 := u3x0 (d3417 v h) (neg2 b29) (neg2 b187)
  have b31 : ¬ v 31 := u4x3 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b29)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b100 : ¬ v 100 := u3x0 (d3428 v h) (neg2 b29) (neg2 b187)
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b36 : ¬ v 36 := u3x2 (d3152 v h) (neg2 b91) (neg2 b60)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b194 : ¬ v 194 := u4x3 h.g13.c2026 (neg2 b91) (neg2 b99) (neg2 b187)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b214 : ¬ v 214 := u2x0 h.g10.c1444 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b32 : ¬ v 32 := u4x3 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b29)
  have b17 : ¬ v 17 := u4x2 h.g1.c138 (neg2 b6) (neg2 b8) (neg2 b18)
  have b15 : ¬ v 15 := u4x2 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b18)
  have b25 : ¬ v 25 := u4x3 h.g2.c239 (neg2 b16) (neg2 b18) (neg2 b23)
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b123 : ¬ v 123 := u2x0 h.g5.c761 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b159 : ¬ v 159 := u3x0 h.g7.c1001 (neg2 b86) b32
  have b124 : ¬ v 124 := u3x0 h.g5.c773 (neg2 b86) b32
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b201 : ¬ v 201 := u18x0 (d3429 v h) b248 b196 b192 b22 b25 b15 b17 b32 (neg2 b23) b194 (neg2 b78) (neg2 b51) b31 (neg2 b16) b190 (neg2 b77) (neg2 b86)
  have b191 : v 191 := u13x0 (d3430 v h) b196 b192 b159 b194 (neg2 b8) (neg2 b51) (neg2 b99) b119 b154 b190 (neg2 b6) (neg2 b95)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b155 : ¬ v 155 := u3x1 h.g12.c1782 (neg2 b249) b32
  have b129 : v 129 := u3x1 (d3074 v h) (neg2 b125) b128
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b87 : v 87 := u2x1 h.g6.c799 (neg2 b129)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b144 : ¬ v 144 := u3x0 h.g6.c909 (neg2 b87) b36
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b215 : ¬ v 215 := u3x0 h.g10.c1462 (neg2 b55) b25
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b105 : ¬ v 105 := u12x0 (d3270 v h) b215 (neg2 b170) b211 b22 (neg2 b23) (neg2 b78) (neg2 b16) (neg2 b77) b214 b210 b15
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  exact u2x2 h.g8.c1129 (neg2 b178) b105

theorem d3432 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b29 : ¬ v 29 := u2x0 (d3431 v h) (neg2 b187)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b52 : ¬ v 52 := u3x1 h.g8.c1168 (neg2 b187) b3
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b105 : ¬ v 105 := u3x0 (d3070 v h) b109 b108
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  exact u2x2 h.g8.c1136 (neg2 b179) b140

theorem d3433 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 51 ∨ ¬ v 96 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b29 : ¬ v 29 := u2x0 (d3431 v h) (neg2 b187)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b140 : ¬ v 140 := u3x1 h.g9.c1317 (neg2 b201) b29
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b30 : v 30 := u3x2 h.g12.c1766 (neg2 b247) (neg2 b53)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b16 : ¬ v 16 := u4x0 h.g2.c260 (neg2 b18) (neg2 b30) (neg2 b32)
  have b38 : ¬ v 38 := u4x3 h.g3.c385 (neg2 b30) (neg2 b31) (neg2 b37)
  have b39 : ¬ v 39 := u4x3 h.g3.c386 (neg2 b30) (neg2 b32) (neg2 b37)
  have b114 : ¬ v 114 := u3x0 h.g5.c709 (neg2 b84) b16
  have b191 : ¬ v 191 := u3x0 h.g8.c1214 (neg2 b53) b16
  have b153 : ¬ v 153 := u3x0 h.g7.c964 (neg2 b80) b38
  have b158 : ¬ v 158 := u3x0 h.g7.c995 (neg2 b80) b39
  have b192 : v 192 := u8x1 (d3403 v h) (neg2 b51) b158 b191 b153 b159 (neg2 b31) (neg2 b96)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b15 : v 15 := u3x2 h.g8.c1220 (neg2 b192) (neg2 b105)
  have b118 : v 118 := u3x2 (d3072 v h) (neg2 b115) b119
  have b8 : ¬ v 8 := u4x1 h.g1.c129 (neg2 b3) (neg2 b15) (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g1.c130 (neg2 b3) (neg2 b15) (neg2 b19)
  have b6 : v 6 := u3x2 h.g5.c732 (neg2 b118) (neg2 b76)
  have b4 : v 4 := u10x2 (d3234 v h) b208 b129 b169 b149 b114 b8 (neg2 b76) b164 b10
  exact u4x4 h.g1.c175 (neg2 b4) (neg2 b6) (neg2 b30) (neg2 b31)

theorem d3434 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 96 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b29 : ¬ v 29 := u2x0 (d3431 v h) (neg2 b187)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b199 : ¬ v 199 := u7x0 (d2797 v h) (neg2 b53) (neg2 b31) (neg2 b24) (neg2 b104) (neg2 b100) b194
  have b201 : ¬ v 201 := u4x0 (d3433 v h) (neg2 b51) (neg2 b96) (neg2 b187)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b105 : ¬ v 105 := u3x1 h.g9.c1310 (neg2 b200) b29
  have b128 : v 128 := u3x2 (d3074 v h) (neg2 b125) b129
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b80 : v 80 := u2x1 h.g5.c792 (neg2 b128)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b36 : ¬ v 36 := u5x4 (d3151 v h) (neg2 b80) (neg2 b96) (neg2 b91) (neg2 b51)
  have b143 : ¬ v 143 := u3x0 h.g6.c902 (neg2 b80) b36
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  exact u4x4 (d2465 v h) (neg2 b140) b143 b144 b142

theorem d3435 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 206 ∨ ¬ v 160 ∨ ¬ v 96 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b51 : ¬ v 51 := u3x0 (d3434 v h) (neg2 b96) (neg2 b187)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b179 : ¬ v 179 := u4x2 h.g13.c1880 (neg2 b61) (neg2 b91) (neg2 b187)
  have b178 : ¬ v 178 := u4x2 h.g13.c1879 (neg2 b61) (neg2 b91) (neg2 b187)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b54 : ¬ v 54 := u3x1 h.g8.c1169 (neg2 b187) b6
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b4 : v 4 := u7x6 (d3328 v h) (neg2 b187) b192 b208 b169 (neg2 b76) b6
  have b74 : ¬ v 74 := u11x0 (d3406 v h) b179 b178 (neg2 b75) b192 b206 b134 b191 b169 b6 (neg2 b76)
  have b163 : ¬ v 163 := u5x0 (d3405 v h) (neg2 b75) (neg2 b2) (neg2 b4) (neg2 b76)
  have b162 : ¬ v 162 := u2x0 h.g7.c1012 b74
  exact u4x4 (d2469 v h) (neg2 b160) b162 b163 b164

theorem d3436 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 160 ∨ ¬ v 96 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b206 : ¬ v 206 := fun z => rejected (Or.inl z)
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b51 : ¬ v 51 := u3x0 (d3434 v h) (neg2 b96) (neg2 b187)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b179 : ¬ v 179 := u4x2 h.g13.c1880 (neg2 b61) (neg2 b91) (neg2 b187)
  have b178 : ¬ v 178 := u4x2 h.g13.c1879 (neg2 b61) (neg2 b91) (neg2 b187)
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u5x0 (d3435 v h) b206 (neg2 b160) (neg2 b96) (neg2 b187)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b163 : ¬ v 163 := u3x0 h.g7.c1022 (neg2 b76) b10
  have b209 : ¬ v 209 := u3x0 h.g10.c1403 (neg2 b160) b10
  have b162 : v 162 := u4x1 (d2469 v h) (neg2 b160) b163 b164
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b74 : v 74 := u2x1 h.g7.c1012 (neg2 b162)
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b4 : v 4 := u3x2 h.g10.c1386 (neg2 b207) (neg2 b53)
  have b176 : ¬ v 176 := u2x0 h.g7.c1114 (neg2 b74)
  have b12 : v 12 := u3x2 h.g8.c1172 (neg2 b187) (neg2 b57)
  have b177 : v 177 := u4x1 h.g7.c1106 b176 b178 b179
  have b11 : ¬ v 11 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b12)
  exact u3x3 h.g8.c1127 (neg2 b177) (neg2 b57) b11

theorem d3437 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 96 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b206 : v 206 := u4x0 (d3436 v h) (neg2 b160) (neg2 b96) (neg2 b187)
  have b74 : ¬ v 74 := u2x1 h.g10.c1376 (neg2 b206)
  have b162 : ¬ v 162 := u2x0 h.g7.c1012 b74
  have b163 : v 163 := u4x2 (d2469 v h) (neg2 b160) b162 b164
  have b10 : v 10 := u3x2 h.g7.c1022 (neg2 b163) (neg2 b76)
  have b8 : ¬ v 8 := u4x0 h.g1.c142 (neg2 b10) (neg2 b18) (neg2 b19)
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b182 : ¬ v 182 := u3x1 h.g10.c1380 (neg2 b206) b8
  exact u2x2 h.g9.c1233 b182 b55

theorem d3438 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 8 ∨ ¬ v 96 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  have b206 : ¬ v 206 := u3x0 h.g10.c1380 (neg2 b182) b8
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b51 : ¬ v 51 := u3x0 (d3434 v h) (neg2 b96) (neg2 b187)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b179 : ¬ v 179 := u4x2 h.g13.c1880 (neg2 b61) (neg2 b91) (neg2 b187)
  have b178 : ¬ v 178 := u4x2 h.g13.c1879 (neg2 b61) (neg2 b91) (neg2 b187)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b54 : ¬ v 54 := u3x1 h.g8.c1169 (neg2 b187) b6
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b181 : v 181 := u2x0 h.g8.c1188 b54
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b4 : v 4 := u7x6 (d3328 v h) (neg2 b187) b192 b208 b169 (neg2 b76) b6
  have b74 : ¬ v 74 := u11x0 (d3406 v h) b179 b178 (neg2 b75) b192 b206 b134 b191 b169 b6 (neg2 b76)
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b12 : v 12 := u3x2 h.g8.c1172 (neg2 b187) (neg2 b57)
  have b11 : ¬ v 11 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b12)
  have b177 : ¬ v 177 := u3x0 h.g8.c1127 (neg2 b57) b11
  have b176 : v 176 := u4x0 h.g7.c1106 b177 b178 b179
  have b5 : v 5 := u3x2 h.g7.c1116 (neg2 b176) (neg2 b181)
  have b7 : v 7 := u3x2 h.g7.c1117 (neg2 b176) (neg2 b182)
  exact u4x4 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31) (neg2 b32)

theorem d3439 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 96 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b160 : ¬ v 160 := u3x0 (d3437 v h) (neg2 b96) (neg2 b187)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b51 : ¬ v 51 := u3x0 (d3434 v h) (neg2 b96) (neg2 b187)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b204 : ¬ v 204 := u2x0 h.g10.c1354 b130
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b29 : ¬ v 29 := u2x0 (d3431 v h) (neg2 b187)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  have b6 : v 6 := u4x0 (d3438 v h) b8 (neg2 b96) (neg2 b187)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b56 : ¬ v 56 := u3x1 h.g8.c1171 (neg2 b187) b10
  have b128 : ¬ v 128 := u3x0 h.g5.c794 (neg2 b76) b10
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b198 : v 198 := u4x0 h.g9.c1286 b199 b200 b201
  have b74 : ¬ v 74 := u2x1 h.g9.c1294 (neg2 b198)
  have b191 : ¬ v 191 := u4x2 h.g13.c2125 (neg2 b96) (neg2 b104) (neg2 b198)
  have b192 : ¬ v 192 := u4x2 h.g13.c2126 (neg2 b96) (neg2 b104) (neg2 b198)
  have b193 : ¬ v 193 := u4x2 h.g13.c2127 (neg2 b96) (neg2 b104) (neg2 b198)
  have b175 : ¬ v 175 := u3x1 h.g9.c1295 (neg2 b198) b29
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b190 : v 190 := u4x0 h.g8.c1196 b191 b192 b193
  have b52 : v 52 := u2x1 h.g7.c1098 b175
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b181 : v 181 := u2x1 h.g8.c1197 (neg2 b190)
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  have b202 : v 202 := u5x1 h.g9.c1331 (neg2 b75) b203 b204 b205
  have b5 : v 5 := u3x2 h.g9.c1342 (neg2 b202) (neg2 b181)
  have b7 : v 7 := u3x2 h.g9.c1343 (neg2 b202) (neg2 b182)
  exact u4x4 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31) (neg2 b32)

theorem d3440 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d3402 v h) 
  have b29 : ¬ v 29 := u2x0 (d3431 v h) (neg2 b187)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b31 : v 31 := u3x2 (d3210 v h) (neg2 b96) b102
  have b88 : ¬ v 88 := u4x1 (d2780 v h) (neg2 b96) b98 (neg2 b104)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b204 : ¬ v 204 := u2x0 h.g10.c1354 b130
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b51 : ¬ v 51 := u3x0 (d3434 v h) (neg2 b96) (neg2 b187)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b178 : ¬ v 178 := u4x2 h.g13.c1879 (neg2 b61) (neg2 b91) (neg2 b187)
  have b179 : ¬ v 179 := u4x2 h.g13.c1880 (neg2 b61) (neg2 b91) (neg2 b187)
  have b160 : ¬ v 160 := u3x0 (d3437 v h) (neg2 b96) (neg2 b187)
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b8 : v 8 := u3x0 (d3439 v h) (neg2 b96) (neg2 b187)
  have b6 : ¬ v 6 := u4x0 h.g1.c180 (neg2 b8) (neg2 b31) (neg2 b32)
  have b10 : ¬ v 10 := u4x1 h.g1.c142 (neg2 b8) (neg2 b18) (neg2 b19)
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b54 : ¬ v 54 := u3x1 h.g8.c1169 (neg2 b187) b6
  have b56 : ¬ v 56 := u3x1 h.g8.c1171 (neg2 b187) b10
  have b128 : ¬ v 128 := u3x0 h.g5.c794 (neg2 b76) b10
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b181 : v 181 := u2x0 h.g8.c1188 b54
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b206 : ¬ v 206 := u3x0 h.g10.c1379 (neg2 b181) b6
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b4 : v 4 := u7x6 (d3328 v h) (neg2 b187) b192 b208 b169 (neg2 b76) b6
  have b74 : ¬ v 74 := u11x0 (d3406 v h) b179 b178 (neg2 b75) b192 b206 b134 b191 b169 b6 (neg2 b76)
  have b198 : v 198 := u4x0 h.g9.c1286 b199 b200 b201
  have b7 : ¬ v 7 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b8)
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b195 : ¬ v 195 := u4x2 h.g14.c2155 (neg2 b100) (neg2 b104) (neg2 b198)
  have b197 : ¬ v 197 := u4x2 h.g14.c2157 (neg2 b100) (neg2 b104) (neg2 b198)
  have b196 : ¬ v 196 := u4x2 h.g14.c2156 (neg2 b100) (neg2 b104) (neg2 b198)
  have b175 : ¬ v 175 := u3x1 h.g9.c1295 (neg2 b198) b29
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b194 : v 194 := u4x0 h.g9.c1241 b195 b196 b197
  have b52 : v 52 := u2x1 h.g7.c1098 b175
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  have b182 : v 182 := u2x1 h.g9.c1242 (neg2 b194)
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b202 : ¬ v 202 := u3x0 h.g9.c1343 (neg2 b182) b7
  exact u5x5 h.g9.c1331 (neg2 b75) b202 b203 b204 b205

theorem d3441 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 8 ∨ ¬ v 201 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u3x0 h.g4.c590 (neg2 b76) b8
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  have b206 : ¬ v 206 := u3x0 h.g10.c1380 (neg2 b182) b8
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b29 : ¬ v 29 := u2x0 (d3431 v h) (neg2 b187)
  have b140 : ¬ v 140 := u3x1 h.g9.c1317 (neg2 b201) b29
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b108 : v 108 := u3x2 (d3070 v h) (neg2 b105) b109
  have b209 : ¬ v 209 := u3x0 h.g10.c1402 (neg2 b155) b8
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b15 : v 15 := u3x2 h.g5.c671 (neg2 b108) (neg2 b77)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b4 : ¬ v 4 := u4x1 h.g1.c127 (neg2 b3) (neg2 b15) (neg2 b16)
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b87 : v 87 := u2x1 h.g6.c831 (neg2 b134)
  have b34 : v 34 := u3x2 h.g6.c836 (neg2 b134) (neg2 b86)
  have b27 : v 27 := u3x2 h.g6.c835 (neg2 b134) (neg2 b85)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b33 : ¬ v 33 := u4x2 h.g3.c334 (neg2 b26) (neg2 b27) (neg2 b34)
  have b30 : ¬ v 30 := u4x0 h.g3.c386 (neg2 b32) (neg2 b37) (neg2 b39)
  exact u7x7 (d3140 v h) (neg2 b201) b113 b30 b29 b33 (neg2 b86) (neg2 b51)

theorem d3442 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 191 ∨ v 154 ∨ v 249 ∨ ¬ v 27 ∨ ¬ v 34 ∨ v 248 ∨ v 17 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 85 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b190 : ¬ v 190 := u4x3 h.g13.c1996 (neg2 b91) (neg2 b95) (neg2 b187)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b24 : ¬ v 24 := u4x0 h.g2.c329 (neg2 b27) (neg2 b31) (neg2 b34)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b119 : ¬ v 119 := u3x0 h.g5.c741 (neg2 b85) b24
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b152 : v 152 := u7x1 (d3105 v h) b191 b154 (neg2 b77) b17 b119 b190
  have b246 : v 246 := u5x1 h.g12.c1748 (neg2 b86) b247 b248 b249
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  exact u2x2 h.g12.c1756 (neg2 b246) (neg2 b74)

theorem d3443 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ v 8 ∨ ¬ v 201 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b191 : ¬ v 191 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b99 : ¬ v 99 := u3x0 h.g4.c590 (neg2 b76) b8
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b51 : ¬ v 51 := u4x0 (d3441 v h) b8 (neg2 b201) (neg2 b187)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b209 : ¬ v 209 := u9x0 (d3423 v h) (neg2 b15) (neg2 b160) b196 b195 b8 b164 (neg2 b3) (neg2 b77)
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  have b206 : ¬ v 206 := u3x0 h.g10.c1380 (neg2 b182) b8
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b4 : ¬ v 4 := u5x3 (d2504 v h) (neg2 b95) (neg2 b2) (neg2 b75) (neg2 b76)
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b87 : v 87 := u2x1 h.g6.c831 (neg2 b134)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b88 : ¬ v 88 := u4x0 (d2397 v h) (neg2 b39) (neg2 b40) (neg2 b100)
  have b154 : ¬ v 154 := u2x0 h.g7.c965 b88
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b34 : v 34 := u3x2 h.g6.c836 (neg2 b134) (neg2 b86)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b27 : v 27 := u3x2 h.g6.c835 (neg2 b134) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g3.c334 (neg2 b26) (neg2 b27) (neg2 b34)
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b190 : ¬ v 190 := u4x3 h.g13.c1996 (neg2 b91) (neg2 b95) (neg2 b187)
  have b31 : ¬ v 31 := u12x0 (d3442 v h) b191 b154 b249 (neg2 b27) (neg2 b34) b248 b17 (neg2 b5) (neg2 b2) (neg2 b85) (neg2 b187)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b150 : ¬ v 150 := u3x1 h.g9.c1319 (neg2 b201) b31
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d3444 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 54 ∨ v 242 ∨ v 249 ∨ ¬ v 27 ∨ ¬ v 34 ∨ v 248 ∨ v 244 ∨ v 173 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 85 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b24 : ¬ v 24 := u4x0 h.g2.c329 (neg2 b27) (neg2 b31) (neg2 b34)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b243 : ¬ v 243 := u3x0 h.g12.c1730 (neg2 b54) b24
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b246 : v 246 := u5x1 h.g12.c1748 (neg2 b86) b247 b248 b249
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b74 : ¬ v 74 := u2x1 h.g12.c1756 (neg2 b246)
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  exact u2x2 h.g7.c1075 (neg2 b172) b74

theorem d3445 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 201 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b99 : ¬ v 99 := u3x0 h.g4.c590 (neg2 b76) b8
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b206 : ¬ v 206 := u3x0 h.g10.c1380 (neg2 b182) b8
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b51 : ¬ v 51 := u4x0 (d3441 v h) b8 (neg2 b201) (neg2 b187)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b2 : v 2 := u2x1 (d3381 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b4 : ¬ v 4 := u5x3 (d2504 v h) (neg2 b95) (neg2 b2) (neg2 b75) (neg2 b76)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b173 : ¬ v 173 := u5x0 (d2996 v h) (neg2 b3) (neg2 b15) (neg2 b76) (neg2 b77)
  have b209 : ¬ v 209 := u9x0 (d3423 v h) (neg2 b15) (neg2 b160) b196 b195 b8 b164 (neg2 b3) (neg2 b77)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b34 : v 34 := u3x2 h.g6.c836 (neg2 b134) (neg2 b86)
  have b27 : v 27 := u3x2 h.g6.c835 (neg2 b134) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g3.c334 (neg2 b26) (neg2 b27) (neg2 b34)
  have b25 : ¬ v 25 := u4x0 h.g3.c332 (neg2 b27) (neg2 b32) (neg2 b34)
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b242 : ¬ v 242 := u3x0 h.g12.c1723 (neg2 b182) b25
  have b191 : v 191 := u4x0 (d3443 v h) b8 (neg2 b201) (neg2 b187)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b31 : ¬ v 31 := u13x0 (d3444 v h) (neg2 b54) b242 b249 (neg2 b27) (neg2 b34) b248 b244 b173 (neg2 b5) (neg2 b2) (neg2 b85) (neg2 b53)
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b246 : v 246 := u5x1 h.g12.c1748 (neg2 b86) b247 b248 b249
  have b183 : ¬ v 183 := u3x1 h.g12.c1761 (neg2 b246) b33
  have b56 : v 56 := u2x1 h.g9.c1278 b183
  have b19 : v 19 := u3x2 h.g8.c1216 (neg2 b191) (neg2 b56)
  have b10 : v 10 := u3x2 h.g8.c1171 (neg2 b187) (neg2 b56)
  exact u4x4 h.g1.c130 (neg2 b3) (neg2 b10) (neg2 b15) (neg2 b19)

theorem d3446 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 8 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b29 : ¬ v 29 := u2x0 (d3431 v h) (neg2 b187)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b32 : ¬ v 32 := u4x3 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b31)
  have b100 : ¬ v 100 := u3x0 (d2819 v h) b32 b102
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b80 : ¬ v 80 := u4x1 (d3136 v h) (neg2 b78) (neg2 b95) (neg2 b91)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b30 : ¬ v 30 := u4x2 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b31)
  have b247 : v 247 := u5x1 (d3214 v h) b80 (neg2 b86) (neg2 b51) b29
  exact u3x3 h.g12.c1766 (neg2 b247) (neg2 b53) b30

theorem d3447 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b80 : v 80 := u2x1 h.g5.c730 (neg2 b118)
  have b17 : v 17 := u3x2 h.g5.c733 (neg2 b118) (neg2 b77)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  exact u4x4 h.g2.c280 (neg2 b16) (neg2 b17) (neg2 b37) (neg2 b38)

theorem d3448 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 201 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b8 : v 8 := u3x0 (d3445 v h) (neg2 b201) (neg2 b187)
  have b31 : ¬ v 31 := u3x0 (d3446 v h) (neg2 b8) (neg2 b187)
  have b150 : ¬ v 150 := u3x1 h.g9.c1319 (neg2 b201) b31
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b190 : ¬ v 190 := u4x3 h.g13.c1996 (neg2 b91) (neg2 b95) (neg2 b187)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b118 : ¬ v 118 := u2x0 (d3447 v h) (neg2 b187)
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b207 : ¬ v 207 := u4x0 (d3421 v h) (neg2 b191) (neg2 b16) (neg2 b187)
  have b29 : ¬ v 29 := u2x0 (d3431 v h) (neg2 b187)
  have b140 : ¬ v 140 := u3x1 h.g9.c1317 (neg2 b201) b29
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b80 : v 80 := u5x0 (d3214 v h) b247 (neg2 b86) (neg2 b51) b29
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b78 : ¬ v 78 := u4x0 (d3136 v h) (neg2 b80) (neg2 b95) (neg2 b91)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b39 : ¬ v 39 := u4x3 h.g1.c201 (neg2 b6) (neg2 b8) (neg2 b38)
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b87 : ¬ v 87 := u3x1 h.g4.c600 (neg2 b100) b39
  have b33 : v 33 := u3x2 h.g12.c1783 (neg2 b249) (neg2 b160)
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b10 : ¬ v 10 := u4x1 h.g1.c184 (neg2 b8) (neg2 b32) (neg2 b33)
  have b130 : ¬ v 130 := u2x1 (d3075 v h) b134
  have b209 : ¬ v 209 := u3x0 h.g10.c1403 (neg2 b160) b10
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  exact u5x5 h.g10.c1368 (neg2 b76) b206 b207 b208 b209

theorem d3449 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 201 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b51 : ¬ v 51 := u3x0 (d3448 v h) (neg2 b201) (neg2 b187)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b8 : v 8 := u3x0 (d3445 v h) (neg2 b201) (neg2 b187)
  have b31 : ¬ v 31 := u3x0 (d3446 v h) (neg2 b8) (neg2 b187)
  have b150 : ¬ v 150 := u3x1 h.g9.c1319 (neg2 b201) b31
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b190 : ¬ v 190 := u4x3 h.g13.c1996 (neg2 b91) (neg2 b95) (neg2 b187)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b118 : ¬ v 118 := u2x0 (d3447 v h) (neg2 b187)
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b19 : ¬ v 19 := u4x3 h.g1.c130 (neg2 b3) (neg2 b10) (neg2 b15)
  have b33 : ¬ v 33 := u4x3 h.g1.c184 (neg2 b8) (neg2 b10) (neg2 b32)
  have b56 : ¬ v 56 := u3x1 h.g8.c1216 (neg2 b191) b19
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b183 : v 183 := u2x0 h.g9.c1278 b56
  have b246 : v 246 := u5x1 h.g12.c1748 (neg2 b86) b247 b248 b249
  exact u3x3 h.g12.c1761 (neg2 b246) (neg2 b183) b33

theorem d3450 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b118 : ¬ v 118 := u2x0 (d3447 v h) (neg2 b187)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b190 : ¬ v 190 := u4x3 h.g13.c1996 (neg2 b91) (neg2 b95) (neg2 b187)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b8 : v 8 := u3x0 (d3445 v h) (neg2 b201) (neg2 b187)
  have b31 : ¬ v 31 := u3x0 (d3446 v h) (neg2 b8) (neg2 b187)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b150 : ¬ v 150 := u3x1 h.g9.c1319 (neg2 b201) b31
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b51 : ¬ v 51 := u3x0 (d3448 v h) (neg2 b201) (neg2 b187)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b123 : ¬ v 123 := u3x0 (d2551 v h) (neg2 b95) b60
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b164 : ¬ v 164 := u2x0 (d2615 v h) (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b18 : ¬ v 18 := u4x3 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b15)
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b55 : ¬ v 55 := u3x1 h.g8.c1215 (neg2 b191) b18
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b10 : ¬ v 10 := u3x0 (d3449 v h) (neg2 b201) (neg2 b187)
  have b163 : ¬ v 163 := u3x0 h.g7.c1022 (neg2 b76) b10
  have b162 : v 162 := u4x1 (d2469 v h) (neg2 b160) b163 b164
  have b74 : v 74 := u2x1 h.g7.c1012 (neg2 b162)
  have b194 : ¬ v 194 := u2x0 h.g9.c1249 (neg2 b74)
  have b246 : ¬ v 246 := u2x0 h.g12.c1756 (neg2 b74)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b33 : v 33 := u3x2 h.g12.c1783 (neg2 b249) (neg2 b160)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b28 : v 28 := u3x2 h.g9.c1277 (neg2 b197) (neg2 b170)
  exact u4x4 h.g3.c335 (neg2 b26) (neg2 b28) (neg2 b33) (neg2 b35)

theorem d3452 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 249 ∨ v 191 ∨ ¬ v 31 ∨ v 8 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b169 : v 169 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inl z))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u3x0 h.g4.c590 (neg2 b76) b8
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b201 : ¬ v 201 := u2x0 (d3450 v h) (neg2 b187)
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b51 : ¬ v 51 := u6x0 (d3425 v h) b201 b196 b195 (neg2 b100) (neg2 b104)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b2 : v 2 := u5x4 (d3395 v h) b195 b196 (neg2 b100) b201
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b34 : v 34 := u3x2 h.g7.c1064 (neg2 b169) (neg2 b86)
  have b27 : v 27 := u3x2 h.g7.c1063 (neg2 b169) (neg2 b85)
  have b24 : ¬ v 24 := u4x0 h.g2.c329 (neg2 b27) (neg2 b31) (neg2 b34)
  have b154 : v 154 := u12x2 (d3442 v h) (neg2 b31) b191 b249 (neg2 b27) (neg2 b34) b248 b17 (neg2 b5) (neg2 b2) (neg2 b85) (neg2 b187)
  exact u3x3 (d2370 v h) b24 (neg2 b154) (neg2 b95)

theorem d3453 (v : Nat → Prop) (h : Inputs v) : v 249 ∨ v 191 ∨ ¬ v 31 ∨ v 8 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b249 : ¬ v 249 := fun z => rejected (Or.inl z)
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b99 : ¬ v 99 := u3x0 h.g4.c590 (neg2 b76) b8
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b201 : ¬ v 201 := u2x0 (d3450 v h) (neg2 b187)
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b51 : ¬ v 51 := u6x0 (d3425 v h) b201 b196 b195 (neg2 b100) (neg2 b104)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b2 : v 2 := u5x4 (d3395 v h) b195 b196 (neg2 b100) b201
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b4 : ¬ v 4 := u5x3 (d2504 v h) (neg2 b95) (neg2 b2) (neg2 b75) (neg2 b76)
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  have b186 : ¬ v 186 := u3x0 h.g8.c1162 (neg2 b182) b8
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b246 : v 246 := u5x1 h.g12.c1748 (neg2 b86) b247 b248 b249
  have b74 : ¬ v 74 := u2x1 h.g12.c1756 (neg2 b246)
  have b169 : ¬ v 169 := u6x0 (d3452 v h) b249 b191 (neg2 b31) b8 (neg2 b187)
  have b208 : v 208 := u9x2 (d3232 v h) b74 b186 b188 b169 b149 b8 (neg2 b76) b4
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b34 : v 34 := u3x2 h.g6.c836 (neg2 b134) (neg2 b86)
  have b27 : v 27 := u3x2 h.g6.c835 (neg2 b134) (neg2 b85)
  have b24 : ¬ v 24 := u4x0 h.g2.c329 (neg2 b27) (neg2 b31) (neg2 b34)
  have b154 : v 154 := u12x2 (d3442 v h) (neg2 b31) b191 b249 (neg2 b27) (neg2 b34) b248 b17 (neg2 b5) (neg2 b2) (neg2 b85) (neg2 b187)
  exact u3x3 (d2370 v h) b24 (neg2 b154) (neg2 b95)

theorem d3454 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 199 ∨ v 8 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u3x0 h.g4.c590 (neg2 b76) b8
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b201 : ¬ v 201 := u2x0 (d3450 v h) (neg2 b187)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b194 : ¬ v 194 := u2x0 h.g9.c1249 (neg2 b74)
  have b198 : ¬ v 198 := u2x0 h.g9.c1294 (neg2 b74)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  exact u4x4 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197) (neg2 b200)

theorem d3455 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 54 ∨ v 249 ∨ ¬ v 31 ∨ v 248 ∨ v 244 ∨ v 173 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 182 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b169 : v 169 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b182 : v 182 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b34 : v 34 := u3x2 h.g7.c1064 (neg2 b169) (neg2 b86)
  have b27 : v 27 := u3x2 h.g7.c1063 (neg2 b169) (neg2 b85)
  have b25 : ¬ v 25 := u4x0 h.g3.c332 (neg2 b27) (neg2 b32) (neg2 b34)
  have b242 : v 242 := u13x2 (d3444 v h) (neg2 b31) (neg2 b54) b249 (neg2 b27) (neg2 b34) b248 b244 b173 (neg2 b5) (neg2 b2) (neg2 b85) (neg2 b53)
  exact u3x3 h.g12.c1723 (neg2 b242) (neg2 b182) b25

theorem d3456 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 8 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u3x0 h.g4.c590 (neg2 b76) b8
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b201 : ¬ v 201 := u2x0 (d3450 v h) (neg2 b187)
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b51 : ¬ v 51 := u6x0 (d3425 v h) b201 b196 b195 (neg2 b100) (neg2 b104)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b173 : ¬ v 173 := u5x0 (d2996 v h) (neg2 b3) (neg2 b15) (neg2 b76) (neg2 b77)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b2 : v 2 := u5x4 (d3395 v h) b195 b196 (neg2 b100) b201
  have b4 : ¬ v 4 := u5x3 (d2504 v h) (neg2 b95) (neg2 b2) (neg2 b75) (neg2 b76)
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  have b186 : ¬ v 186 := u3x0 h.g8.c1162 (neg2 b182) b8
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b113 : ¬ v 113 := u3x0 (d2616 v h) (neg2 b95) (neg2 b91)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b110 : ¬ v 110 := u3x0 (d3071 v h) b114 b113
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b74 : ¬ v 74 := u4x0 (d3454 v h) b199 b8 (neg2 b187)
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b191 : v 191 := u5x1 (d3453 v h) b249 (neg2 b31) b8 (neg2 b187)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b169 : ¬ v 169 := u13x0 (d3455 v h) (neg2 b54) b249 (neg2 b31) b248 b244 b173 (neg2 b5) (neg2 b2) (neg2 b32) (neg2 b85) (neg2 b182) (neg2 b53)
  have b208 : v 208 := u9x2 (d3232 v h) b74 b186 b188 b169 b149 b8 (neg2 b76) b4
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b34 : v 34 := u3x2 h.g6.c836 (neg2 b134) (neg2 b86)
  have b27 : v 27 := u3x2 h.g6.c835 (neg2 b134) (neg2 b85)
  have b25 : ¬ v 25 := u4x0 h.g3.c332 (neg2 b27) (neg2 b32) (neg2 b34)
  have b242 : v 242 := u13x2 (d3444 v h) (neg2 b31) (neg2 b54) b249 (neg2 b27) (neg2 b34) b248 b244 b173 (neg2 b5) (neg2 b2) (neg2 b85) (neg2 b53)
  exact u3x3 h.g12.c1723 (neg2 b242) (neg2 b182) b25

theorem d3457 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ v 8 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b191 : ¬ v 191 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : ¬ v 31 := u3x0 (d3456 v h) b8 (neg2 b187)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u3x0 h.g4.c590 (neg2 b76) b8
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b201 : ¬ v 201 := u2x0 (d3450 v h) (neg2 b187)
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b51 : ¬ v 51 := u6x0 (d3425 v h) b201 b196 b195 (neg2 b100) (neg2 b104)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b179 : ¬ v 179 := u4x2 h.g13.c1880 (neg2 b61) (neg2 b91) (neg2 b187)
  have b178 : ¬ v 178 := u4x2 h.g13.c1879 (neg2 b61) (neg2 b91) (neg2 b187)
  have b190 : ¬ v 190 := u4x3 h.g13.c1996 (neg2 b91) (neg2 b95) (neg2 b187)
  have b29 : ¬ v 29 := u2x0 (d3431 v h) (neg2 b187)
  have b247 : v 247 := u8x2 (d3426 v h) b191 b248 b17 b31 b190 (neg2 b77) (neg2 b86)
  have b152 : v 152 := u7x1 (d3105 v h) b191 b154 (neg2 b77) b17 b119 b190
  have b52 : ¬ v 52 := u3x1 h.g12.c1765 (neg2 b247) b29
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b176 : ¬ v 176 := u2x0 h.g7.c1114 (neg2 b74)
  exact u4x4 h.g7.c1106 b176 b177 b178 b179

theorem d3458 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 8 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b169 : v 169 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u3x0 h.g4.c590 (neg2 b76) b8
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b201 : ¬ v 201 := u2x0 (d3450 v h) (neg2 b187)
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b51 : ¬ v 51 := u6x0 (d3425 v h) b201 b196 b195 (neg2 b100) (neg2 b104)
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : ¬ v 31 := u3x0 (d3456 v h) b8 (neg2 b187)
  have b191 : v 191 := u3x0 (d3457 v h) b8 (neg2 b187)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b173 : ¬ v 173 := u5x0 (d2996 v h) (neg2 b3) (neg2 b15) (neg2 b76) (neg2 b77)
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b74 : ¬ v 74 := u4x0 (d3454 v h) b199 b8 (neg2 b187)
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b246 : v 246 := u5x1 h.g12.c1748 (neg2 b86) b247 b248 b249
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b34 : v 34 := u3x2 h.g7.c1064 (neg2 b169) (neg2 b86)
  have b27 : v 27 := u3x2 h.g7.c1063 (neg2 b169) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g3.c334 (neg2 b26) (neg2 b27) (neg2 b34)
  have b25 : ¬ v 25 := u4x0 h.g3.c332 (neg2 b27) (neg2 b32) (neg2 b34)
  have b183 : ¬ v 183 := u3x1 h.g12.c1761 (neg2 b246) b33
  have b242 : ¬ v 242 := u3x0 h.g12.c1723 (neg2 b182) b25
  have b56 : v 56 := u2x1 h.g9.c1278 b183
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b19 : v 19 := u3x2 h.g8.c1216 (neg2 b191) (neg2 b56)
  have b23 : v 23 := u3x2 h.g12.c1729 (neg2 b243) (neg2 b53)
  exact u4x4 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b23) (neg2 b26)

theorem d3459 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b201 : ¬ v 201 := u2x0 (d3450 v h) (neg2 b187)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b99 : ¬ v 99 := u3x0 h.g4.c590 (neg2 b76) b8
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b55 : ¬ v 55 := u3x1 h.g8.c1170 (neg2 b187) b8
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b206 : ¬ v 206 := u3x0 h.g10.c1380 (neg2 b182) b8
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b51 : ¬ v 51 := u6x0 (d3425 v h) b201 b196 b195 (neg2 b100) (neg2 b104)
  have b2 : v 2 := u5x4 (d3395 v h) b195 b196 (neg2 b100) b201
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b138 : ¬ v 138 := u4x3 (d2178 v h) (neg2 b75) (neg2 b95) (neg2 b76)
  have b4 : ¬ v 4 := u5x3 (d2504 v h) (neg2 b95) (neg2 b2) (neg2 b75) (neg2 b76)
  have b173 : ¬ v 173 := u5x0 (d2996 v h) (neg2 b3) (neg2 b15) (neg2 b76) (neg2 b77)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b31 : ¬ v 31 := u3x0 (d3456 v h) b8 (neg2 b187)
  have b191 : v 191 := u3x0 (d3457 v h) b8 (neg2 b187)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b74 : ¬ v 74 := u4x0 (d3454 v h) b199 b8 (neg2 b187)
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b246 : v 246 := u5x1 h.g12.c1748 (neg2 b86) b247 b248 b249
  have b169 : ¬ v 169 := u3x0 (d3458 v h) b8 (neg2 b187)
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b134 : v 134 := u2x0 (d3075 v h) (neg2 b130)
  have b87 : v 87 := u2x1 h.g6.c831 (neg2 b134)
  have b34 : v 34 := u3x2 h.g6.c836 (neg2 b134) (neg2 b86)
  have b27 : v 27 := u3x2 h.g6.c835 (neg2 b134) (neg2 b85)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b33 : ¬ v 33 := u4x2 h.g3.c334 (neg2 b26) (neg2 b27) (neg2 b34)
  have b128 : ¬ v 128 := u4x0 (d3129 v h) (neg2 b40) (neg2 b95) (neg2 b76)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b183 : ¬ v 183 := u3x1 h.g12.c1761 (neg2 b246) b33
  have b125 : ¬ v 125 := u3x0 (d3074 v h) b129 b128
  have b198 : ¬ v 198 := u2x0 h.g9.c1287 b183
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d3460 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 191 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b8 : v 8 := u2x0 (d3459 v h) (neg2 b187)
  have b31 : ¬ v 31 := u3x0 (d3446 v h) (neg2 b8) (neg2 b187)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b118 : ¬ v 118 := u2x0 (d3447 v h) (neg2 b187)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b190 : ¬ v 190 := u4x3 h.g13.c1996 (neg2 b91) (neg2 b95) (neg2 b187)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b176 : ¬ v 176 := u2x0 h.g7.c1114 (neg2 b74)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b29 : ¬ v 29 := u2x0 (d3431 v h) (neg2 b187)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b105 : ¬ v 105 := u3x1 h.g12.c1772 (neg2 b248) b29
  have b138 : v 138 := u2x1 (d3076 v h) (neg2 b135)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b75 : ¬ v 75 := u4x0 (d2178 v h) (neg2 b95) (neg2 b76) (neg2 b138)
  have b21 : v 21 := u3x2 h.g6.c858 (neg2 b138) (neg2 b77)
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b15 : ¬ v 15 := u4x2 h.g1.c132 (neg2 b3) (neg2 b14) (neg2 b21)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b140 : ¬ v 140 := u6x0 (d3404 v h) b143 b192 b191 b15 b144
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  exact u4x4 h.g7.c1106 b176 b177 b178 b179

theorem d3461 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 26 ∨ v 191 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b8 : v 8 := u2x0 (d3459 v h) (neg2 b187)
  have b31 : ¬ v 31 := u3x0 (d3446 v h) (neg2 b8) (neg2 b187)
  have b118 : ¬ v 118 := u2x0 (d3447 v h) (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b190 : ¬ v 190 := u4x3 h.g13.c1996 (neg2 b91) (neg2 b95) (neg2 b187)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b249 : ¬ v 249 := u3x0 h.g12.c1781 (neg2 b150) b31
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b246 : ¬ v 246 := u2x0 h.g12.c1756 (neg2 b74)
  have b248 : ¬ v 248 := u3x0 (d3460 v h) b191 (neg2 b187)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b30 : v 30 := u3x2 h.g12.c1766 (neg2 b247) (neg2 b53)
  have b198 : ¬ v 198 := u2x0 h.g9.c1294 (neg2 b74)
  have b201 : ¬ v 201 := u2x0 (d3450 v h) (neg2 b187)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b33 : ¬ v 33 := u4x3 h.g2.c324 (neg2 b23) (neg2 b26) (neg2 b30)
  have b19 : ¬ v 19 := u4x1 h.g2.c240 (neg2 b16) (neg2 b23) (neg2 b26)
  have b128 : v 128 := u6x1 (d3092 v h) b33 b198 b201 (neg2 b247) (neg2 b86)
  exact u3x3 h.g5.c795 (neg2 b128) (neg2 b77) b19

theorem d3462 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 191 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b8 : v 8 := u2x0 (d3459 v h) (neg2 b187)
  have b31 : ¬ v 31 := u3x0 (d3446 v h) (neg2 b8) (neg2 b187)
  have b118 : ¬ v 118 := u2x0 (d3447 v h) (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b190 : ¬ v 190 := u4x3 h.g13.c1996 (neg2 b91) (neg2 b95) (neg2 b187)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b249 : ¬ v 249 := u3x0 h.g12.c1781 (neg2 b150) b31
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b246 : ¬ v 246 := u2x0 h.g12.c1756 (neg2 b74)
  have b248 : ¬ v 248 := u3x0 (d3460 v h) b191 (neg2 b187)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b30 : v 30 := u3x2 h.g12.c1766 (neg2 b247) (neg2 b53)
  have b198 : ¬ v 198 := u2x0 h.g9.c1294 (neg2 b74)
  have b194 : ¬ v 194 := u2x0 h.g9.c1249 (neg2 b74)
  have b201 : ¬ v 201 := u2x0 (d3450 v h) (neg2 b187)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b78 : ¬ v 78 := u3x1 h.g4.c511 (neg2 b91) b23
  have b195 : ¬ v 195 := u3x0 h.g9.c1259 (neg2 b53) b23
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b18 : ¬ v 18 := u4x1 h.g2.c260 (neg2 b16) (neg2 b30) (neg2 b32)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b123 : ¬ v 123 := u3x0 h.g5.c764 (neg2 b77) b18
  have b197 : ¬ v 197 := u4x2 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b200)
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  exact u2x2 h.g9.c1264 (neg2 b196) b120

theorem d3463 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b191 : ¬ v 191 := fun z => rejected (Or.inl z)
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b118 : ¬ v 118 := u2x0 (d3447 v h) (neg2 b187)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b8 : v 8 := u2x0 (d3459 v h) (neg2 b187)
  have b31 : ¬ v 31 := u3x0 (d3446 v h) (neg2 b8) (neg2 b187)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b115 : ¬ v 115 := u3x0 (d3072 v h) b119 b118
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b190 : ¬ v 190 := u4x3 h.g13.c1996 (neg2 b91) (neg2 b95) (neg2 b187)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b249 : ¬ v 249 := u3x0 h.g12.c1781 (neg2 b150) b31
  have b74 : v 74 := u2x1 h.g6.c950 (neg2 b152)
  have b194 : ¬ v 194 := u2x0 h.g9.c1249 (neg2 b74)
  have b246 : ¬ v 246 := u2x0 h.g12.c1756 (neg2 b74)
  have b248 : ¬ v 248 := u3x0 (d3460 v h) b191 (neg2 b187)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b30 : v 30 := u3x2 h.g12.c1766 (neg2 b247) (neg2 b53)
  have b23 : v 23 := u3x0 (d3462 v h) b191 (neg2 b187)
  have b26 : ¬ v 26 := u4x1 (d3461 v h) (neg2 b23) b191 (neg2 b187)
  have b85 : ¬ v 85 := u3x1 h.g4.c639 (neg2 b104) b26
  have b100 : ¬ v 100 := u2x0 h.g4.c595 b85
  have b60 : v 60 := u2x0 (d2634 v h) b100
  have b99 : v 99 := u3x1 (d2456 v h) b100 b98
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b196 : ¬ v 196 := u4x3 h.g13.c2091 (neg2 b95) (neg2 b99) (neg2 b193)
  have b159 : v 159 := u13x3 (d3430 v h) b191 b196 b192 b194 (neg2 b8) (neg2 b51) (neg2 b99) b119 b154 b190 (neg2 b6) (neg2 b95)
  have b32 : ¬ v 32 := u4x3 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b30)
  exact u3x3 h.g7.c1001 (neg2 b159) (neg2 b86) b32

theorem d3464 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b191 : v 191 := u2x0 (d3463 v h) (neg2 b187)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b152 : ¬ v 152 := u2x0 h.g6.c951 (neg2 b54)
  have b8 : v 8 := u2x0 (d3459 v h) (neg2 b187)
  have b31 : ¬ v 31 := u3x0 (d3446 v h) (neg2 b8) (neg2 b187)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b29 : ¬ v 29 := u2x0 (d3431 v h) (neg2 b187)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b75 : ¬ v 75 := u4x0 (d2178 v h) (neg2 b95) (neg2 b76) (neg2 b138)
  have b21 : v 21 := u3x2 h.g6.c858 (neg2 b138) (neg2 b77)
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b15 : ¬ v 15 := u4x2 h.g1.c132 (neg2 b3) (neg2 b14) (neg2 b21)
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b19 : v 19 := u12x7 (d3269 v h) b29 (neg2 b91) b31 (neg2 b16) (neg2 b95) b152 (neg2 b51) (neg2 b86) b15 (neg2 b6) (neg2 b3)
  exact u12x12 (d3252 v h) b29 (neg2 b91) (neg2 b16) b31 (neg2 b95) b152 (neg2 b51) (neg2 b19) (neg2 b104) b15 (neg2 b6) (neg2 b3)

theorem d3465 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b138 : ¬ v 138 := u2x0 (d3464 v h) (neg2 b187)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b8 : v 8 := u2x0 (d3459 v h) (neg2 b187)
  have b31 : ¬ v 31 := u3x0 (d3446 v h) (neg2 b8) (neg2 b187)
  have b191 : v 191 := u2x0 (d3463 v h) (neg2 b187)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b201 : ¬ v 201 := u2x0 (d3450 v h) (neg2 b187)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b29 : ¬ v 29 := u2x0 (d3431 v h) (neg2 b187)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b176 : ¬ v 176 := u2x0 h.g7.c1114 (neg2 b74)
  have b194 : ¬ v 194 := u2x0 h.g9.c1249 (neg2 b74)
  have b198 : ¬ v 198 := u2x0 h.g9.c1294 (neg2 b74)
  have b246 : ¬ v 246 := u2x0 h.g12.c1756 (neg2 b74)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b105 : ¬ v 105 := u3x1 h.g9.c1310 (neg2 b200) b29
  have b140 : ¬ v 140 := u3x1 h.g12.c1779 (neg2 b249) b29
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b177 : v 177 := u4x1 h.g7.c1106 b176 b178 b179
  have b52 : v 52 := u2x1 h.g8.c1121 (neg2 b177)
  have b5 : v 5 := u3x2 h.g8.c1124 (neg2 b177) (neg2 b54)
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b7 : ¬ v 7 := u4x1 h.g0.c12 (neg2 b5) (neg2 b6) (neg2 b8)
  have b100 : v 100 := u2x1 (d2634 v h) b60
  have b123 : ¬ v 123 := u3x0 (d2551 v h) (neg2 b95) b60
  have b55 : ¬ v 55 := u3x1 h.g8.c1125 (neg2 b177) b7
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b197 : ¬ v 197 := u4x2 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b200)
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  exact u2x2 h.g9.c1264 (neg2 b196) b120

theorem d3466 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 100 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b8 : v 8 := u2x0 (d3459 v h) (neg2 b187)
  have b31 : ¬ v 31 := u3x0 (d3446 v h) (neg2 b8) (neg2 b187)
  have b191 : v 191 := u2x0 (d3463 v h) (neg2 b187)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b201 : ¬ v 201 := u2x0 (d3450 v h) (neg2 b187)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b198 : ¬ v 198 := u4x3 h.g14.c2157 (neg2 b100) (neg2 b104) (neg2 b197)
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d3467 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 15 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b191 : v 191 := u2x0 (d3463 v h) (neg2 b187)
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b19 : v 19 := u3x2 h.g8.c1216 (neg2 b191) (neg2 b56)
  have b10 : v 10 := u3x2 h.g8.c1171 (neg2 b187) (neg2 b56)
  exact u4x4 h.g1.c130 (neg2 b3) (neg2 b10) (neg2 b15) (neg2 b19)

theorem d3468 (v : Nat → Prop) (h : Inputs v) : ¬ v 246 ∨ ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b246 : v 246 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b90 : ¬ v 90 := u2x0 h.g4.c501 (neg2 b53)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b74 : ¬ v 74 := u2x0 (d3465 v h) (neg2 b187)
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b138 : ¬ v 138 := u2x0 (d3464 v h) (neg2 b187)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b191 : v 191 := u2x0 (d3463 v h) (neg2 b187)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b8 : v 8 := u2x0 (d3459 v h) (neg2 b187)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b96 : ¬ v 96 := u2x0 (d3440 v h) (neg2 b187)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b29 : ¬ v 29 := u2x0 (d3431 v h) (neg2 b187)
  have b175 : ¬ v 175 := u3x1 h.g12.c1757 (neg2 b246) b29
  have b52 : v 52 := u2x1 h.g7.c1098 b175
  have b15 : v 15 := u3x2 h.g8.c1213 (neg2 b191) (neg2 b52)
  have b173 : ¬ v 173 := u5x0 (d2996 v h) (neg2 b3) (neg2 b15) (neg2 b76) (neg2 b77)
  have b18 : ¬ v 18 := u4x3 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b15)
  have b170 : ¬ v 170 := u3x0 (d2471 v h) b173 b172
  have b55 : ¬ v 55 := u3x1 h.g8.c1215 (neg2 b191) b18
  have b245 : ¬ v 245 := u2x0 h.g12.c1741 b170
  have b182 : v 182 := u2x0 h.g9.c1233 b55
  have b56 : ¬ v 56 := u3x0 (d3467 v h) (neg2 b15) (neg2 b187)
  have b183 : v 183 := u2x0 h.g9.c1278 b56
  have b33 : v 33 := u3x2 h.g12.c1761 (neg2 b246) (neg2 b183)
  have b25 : ¬ v 25 := u4x0 h.g3.c331 (neg2 b26) (neg2 b32) (neg2 b33)
  have b242 : ¬ v 242 := u3x0 h.g12.c1723 (neg2 b182) b25
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b22 : v 22 := u3x2 h.g12.c1728 (neg2 b243) (neg2 b52)
  have b24 : v 24 := u3x2 h.g12.c1730 (neg2 b243) (neg2 b54)
  exact u4x4 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b22) (neg2 b24)

theorem d3469 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 85 ∨ ¬ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b74 : ¬ v 74 := u2x0 (d3465 v h) (neg2 b187)
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  have b138 : ¬ v 138 := u2x0 (d3464 v h) (neg2 b187)
  have b135 : ¬ v 135 := u2x0 (d3076 v h) b138
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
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
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b3 : v 3 := u2x0 (d3432 v h) (neg2 b187)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b124 : ¬ v 124 := u2x0 (d2926 v h) (neg2 b100)
  have b32 : v 32 := u3x1 (d2819 v h) (neg2 b100) b102
  have b197 : ¬ v 197 := u3x0 (d3466 v h) (neg2 b100) (neg2 b187)
  have b246 : ¬ v 246 := u4x0 (d3468 v h) (neg2 b32) (neg2 b85) (neg2 b187)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b21 : v 21 := u3x2 h.g7.c1086 (neg2 b173) (neg2 b77)
  have b15 : ¬ v 15 := u5x2 (d2996 v h) (neg2 b173) (neg2 b3) (neg2 b76) (neg2 b77)
  have b14 : v 14 := u3x2 h.g7.c1085 (neg2 b173) (neg2 b76)
  have b18 : ¬ v 18 := u4x2 h.g1.c144 (neg2 b8) (neg2 b14) (neg2 b21)
  have b61 : ¬ v 61 := u3x0 h.g4.c470 (neg2 b77) b15
  have b123 : ¬ v 123 := u3x0 h.g5.c764 (neg2 b77) b18
  have b55 : ¬ v 55 := u3x1 h.g8.c1215 (neg2 b191) b18
  have b60 : v 60 := u3x0 (d2453 v h) b61 b62
  have b120 : ¬ v 120 := u3x0 (d3073 v h) b124 b123
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b194 : v 194 := u4x0 h.g9.c1241 b195 b196 b197
  exact u2x2 h.g9.c1243 (neg2 b194) (neg2 b51)

end Cached8101.FiveSquare
