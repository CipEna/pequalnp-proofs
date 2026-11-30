import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSquareInput

namespace Cached8101.FiveSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d2167 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 91 ∨ ¬ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b80 : v 80 := u2x1 h.g6.c855 (neg2 b138)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b42 : v 42 := u3x2 h.g7.c1089 (neg2 b173) (neg2 b80)
  have b49 : v 49 := u3x2 h.g6.c861 (neg2 b138) (neg2 b81)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  exact u4x4 h.g3.c431 (neg2 b37) (neg2 b42) (neg2 b44) (neg2 b49)

theorem d2170 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 84 ∨ ¬ v 100 ∨ ¬ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b10 : v 10 := u3x2 h.g4.c637 (neg2 b104) (neg2 b83)
  have b8 : v 8 := u3x2 h.g4.c597 (neg2 b100) (neg2 b83)
  exact u4x4 h.g1.c142 (neg2 b8) (neg2 b10) (neg2 b18) (neg2 b19)

theorem d2175 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 13 ∨ ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d2176 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 194 ∨ v 197 ∨ ¬ v 58 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b196 : ¬ v 196 := u3x0 h.g9.c1270 (neg2 b135) b28
  have b195 : ¬ v 195 := u3x0 h.g9.c1263 (neg2 b58) b28
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d2178 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 95 ∨ ¬ v 76 ∨ ¬ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b14 : v 14 := u3x2 h.g6.c857 (neg2 b138) (neg2 b76)
  have b13 : v 13 := u3x2 h.g6.c856 (neg2 b138) (neg2 b75)
  exact u5x5 (d2175 v h) (neg2 b95) (neg2 b13) (neg2 b75) (neg2 b14) (neg2 b76)

theorem d2181 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 164 ∨ ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 104 ∨ ¬ v 96 ∨ v 198 ∨ ¬ v 76 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b151 : ¬ v 151 := u1x0 h.g6.c943 
  have b161 : ¬ v 161 := u1x0 h.g7.c1005 
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b154 : ¬ v 154 := u3x0 h.g7.c968 (neg2 b84) b17
  have b162 : ¬ v 162 := u2x0 h.g7.c1012 b74
  have b152 : ¬ v 152 := u2x0 h.g6.c950 b74
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b199 : ¬ v 199 := u4x3 h.g13.c2129 (neg2 b96) (neg2 b104) (neg2 b193)
  have b200 : ¬ v 200 := u4x3 h.g13.c2130 (neg2 b96) (neg2 b104) (neg2 b193)
  have b153 : v 153 := u5x3 h.g6.c941 (neg2 b150) b151 b152 b154
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b6 : v 6 := u3x2 h.g6.c960 (neg2 b153) (neg2 b76)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b163 : v 163 := u5x3 h.g7.c1003 (neg2 b160) b161 b162 b164
  exact u3x3 h.g7.c1022 (neg2 b163) (neg2 b76) b10

theorem d2186 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 193 ∨ v 190 ∨ ¬ v 58 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b192 : ¬ v 192 := u3x0 h.g8.c1225 (neg2 b135) b21
  have b191 : ¬ v 191 := u3x0 h.g8.c1218 (neg2 b58) b21
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d2187 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 145 ∨ ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 24 ∨ ¬ v 19 ∨ ¬ v 26 ∨ ¬ v 18 ∨ ¬ v 69 ∨ ¬ v 58 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b35 : ¬ v 35 := u4x3 h.g2.c270 (neg2 b18) (neg2 b21) (neg2 b32)
  have b28 : ¬ v 28 := u4x3 h.g2.c251 (neg2 b19) (neg2 b21) (neg2 b26)
  have b200 : ¬ v 200 := u3x0 h.g9.c1315 (neg2 b135) b35
  have b199 : ¬ v 199 := u3x0 h.g9.c1308 (neg2 b58) b35
  have b197 : v 197 := u5x2 (d2176 v h) b28 b194 (neg2 b58) (neg2 b135)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b23 : v 23 := u3x2 h.g9.c1273 (neg2 b197) (neg2 b145)
  have b30 : v 30 := u3x2 h.g9.c1318 (neg2 b201) (neg2 b145)
  exact u4x4 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d2191 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 99 ∨ v 197 ∨ ¬ v 199 ∨ v 194 ∨ ¬ v 80 ∨ ¬ v 255 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b255 : v 255 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b47 : v 47 := u3x2 h.g13.c1844 (neg2 b255) (neg2 b56)
  have b40 : v 40 := u3x2 h.g4.c633 (neg2 b103) (neg2 b80)
  have b196 : ¬ v 196 := u4x2 h.g14.c2149 (neg2 b99) (neg2 b103) (neg2 b199)
  have b46 : ¬ v 46 := u4x2 h.g3.c436 (neg2 b39) (neg2 b40) (neg2 b47)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : ¬ v 55 := u3x1 h.g13.c1843 (neg2 b255) b46
  exact u2x2 h.g9.c1256 (neg2 b195) b55

theorem d2193 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 145 ∨ ¬ v 5 ∨ ¬ v 150 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b24 : v 24 := u3x2 h.g9.c1274 (neg2 b197) (neg2 b150)
  have b23 : v 23 := u3x2 h.g9.c1273 (neg2 b197) (neg2 b145)
  exact u4x4 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b23) (neg2 b24)

theorem d2195 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ ¬ v 145 ∨ ¬ v 5 ∨ ¬ v 150 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b221 : v 221 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b30 : v 30 := u3x2 h.g11.c1511 (neg2 b221) (neg2 b145)
  have b31 : v 31 := u3x2 h.g11.c1512 (neg2 b221) (neg2 b150)
  exact u4x4 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b30) (neg2 b31)

theorem d2200 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 88 ∨ ¬ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  exact u4x4 h.g3.c439 (neg2 b40) (neg2 b41) (neg2 b47) (neg2 b48)

theorem d2208 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ v 96 ∨ ¬ v 51 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b95 : ¬ v 95 := u2x0 h.g13.c2085 (neg2 b98)
  have b7 : v 7 := u3x2 h.g4.c582 (neg2 b98) (neg2 b51)
  have b8 : v 8 := u3x2 h.g4.c583 (neg2 b98) (neg2 b69)
  have b94 : v 94 := u4x1 h.g4.c531 b93 b95 b96
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b6 : v 6 := u3x2 h.g4.c543 (neg2 b94) (neg2 b69)
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d2209 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ v 26 ∨ v 98 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr z))
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b78 : ¬ v 78 := u3x1 h.g4.c632 (neg2 b103) b26
  have b100 : ¬ v 100 := u2x0 h.g14.c2154 (neg2 b103)
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  exact u4x4 h.g4.c571 b97 b98 b99 b100

theorem d2210 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 98 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr z)
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b99 : ¬ v 99 := u2x0 h.g14.c2145 (neg2 b102)
  have b100 : ¬ v 100 := u2x0 h.g14.c2153 (neg2 b102)
  exact u4x4 h.g4.c571 b97 b98 b99 b100

theorem d2218 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected z)
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b101 : ¬ v 101 := u1x0 h.g4.c613 
  have b83 : v 83 := u2x1 h.g4.c515 (neg2 b92)
  have b94 : ¬ v 94 := u2x1 h.g13.c2003 (neg2 b92)
  have b95 : ¬ v 95 := u2x1 h.g13.c2004 (neg2 b92)
  have b98 : ¬ v 98 := u2x1 h.g13.c2033 (neg2 b92)
  have b99 : ¬ v 99 := u2x1 h.g13.c2034 (neg2 b92)
  have b102 : ¬ v 102 := u2x1 h.g13.c2063 (neg2 b92)
  have b103 : ¬ v 103 := u2x1 h.g13.c2064 (neg2 b92)
  have b96 : v 96 := u4x3 h.g4.c531 b93 b94 b95
  have b100 : v 100 := u4x3 h.g4.c571 b97 b98 b99
  have b104 : v 104 := u4x3 h.g4.c611 b101 b102 b103
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  exact u4x4 (d2170 v h) (neg2 b83) (neg2 b84) (neg2 b100) (neg2 b104)

theorem d2219 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 69 ∨ ¬ v 21 ∨ v 190 ∨ v 193 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b92 : ¬ v 92 := u1x0 (d2218 v h) 
  have b89 : ¬ v 89 := u1x0 h.g4.c493 
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b61 : ¬ v 61 := u2x0 h.g13.c1905 (neg2 b94)
  have b62 : ¬ v 62 := u2x0 h.g13.c1913 (neg2 b94)
  have b91 : ¬ v 91 := u2x0 h.g13.c1995 (neg2 b94)
  have b191 : ¬ v 191 := u2x0 h.g8.c1212 (neg2 b70)
  have b60 : v 60 := u4x1 h.g3.c451 b59 b61 b62
  have b90 : v 90 := u4x1 h.g4.c491 b89 b91 b92
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b189 : ¬ v 189 := u4x2 h.g13.c1993 (neg2 b90) (neg2 b94) (neg2 b192)
  have b14 : ¬ v 14 := u4x1 h.g1.c132 (neg2 b3) (neg2 b15) (neg2 b21)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  exact u3x3 h.g8.c1180 (neg2 b188) (neg2 b135) b14

theorem d2226 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 30 ∨ ¬ v 179 ∨ ¬ v 2 ∨ v 163 ∨ ¬ v 86 ∨ v 162 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b161 : ¬ v 161 := u1x0 h.g7.c1005 
  have b164 : v 164 := u5x4 h.g7.c1003 (neg2 b160) b161 b162 b163
  have b9 : v 9 := u3x2 h.g8.c1140 (neg2 b179) (neg2 b160)
  have b33 : v 33 := u3x2 h.g7.c1032 (neg2 b164) (neg2 b86)
  exact u4x4 h.g0.c72 (neg2 b2) (neg2 b9) (neg2 b30) (neg2 b33)

theorem d2229 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ v 201 ∨ v 128 ∨ v 198 ∨ v 129 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b223 : v 223 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b126 : ¬ v 126 := u1x0 h.g5.c777 
  have b73 : ¬ v 73 := u2x1 h.g11.c1532 (neg2 b223)
  have b56 : ¬ v 56 := u3x1 h.g11.c1537 (neg2 b223) b40
  have b127 : ¬ v 127 := u2x0 h.g5.c784 b73
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b125 : ¬ v 125 := u5x0 h.g5.c775 b126 b127 b128 b129
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  exact u2x2 h.g9.c1309 (neg2 b200) b125

theorem d2230 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 128 ∨ ¬ v 179 ∨ ¬ v 2 ∨ v 222 ∨ v 198 ∨ v 129 ∨ v 40 ∨ ¬ v 86 ∨ ¬ v 80 ∨ v 167 ∨ v 162 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inl z))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b224 : ¬ v 224 := u1x0 h.g11.c1540 
  have b168 : ¬ v 168 := u1x0 h.g7.c1052 
  have b166 : ¬ v 166 := u1x0 h.g7.c1036 
  have b163 : ¬ v 163 := u3x0 h.g7.c1026 (neg2 b80) b40
  have b160 : ¬ v 160 := u7x0 (d2226 v h) (neg2 b30) (neg2 b179) (neg2 b2) b163 (neg2 b86) b162
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b223 : ¬ v 223 := u6x0 (d2229 v h) b201 b128 b198 b129 b40
  have b225 : v 225 := u5x4 h.g11.c1516 (neg2 b80) b222 b223 b224
  have b165 : v 165 := u2x1 h.g11.c1547 (neg2 b225)
  have b169 : v 169 := u5x4 h.g7.c1034 (neg2 b165) b166 b167 b168
  have b11 : v 11 := u3x2 h.g8.c1141 (neg2 b179) (neg2 b165)
  have b34 : v 34 := u3x2 h.g7.c1064 (neg2 b169) (neg2 b86)
  exact u4x4 h.g0.c73 (neg2 b2) (neg2 b11) (neg2 b30) (neg2 b34)

theorem d2236 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 154 ∨ ¬ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b88 : v 88 := u2x1 h.g7.c965 (neg2 b154)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b45 : v 45 := u3x2 h.g4.c561 (neg2 b96) (neg2 b88)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b17 : v 17 := u3x2 h.g7.c968 (neg2 b154) (neg2 b84)
  exact u4x4 h.g2.c307 (neg2 b17) (neg2 b19) (neg2 b45) (neg2 b47)

theorem d2243 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 6 ∨ ¬ v 150 ∨ ¬ v 140 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u3x2 h.g11.c1548 (neg2 b225) (neg2 b140)
  have b38 : v 38 := u3x2 h.g11.c1550 (neg2 b225) (neg2 b150)
  exact u4x4 h.g1.c191 (neg2 b3) (neg2 b6) (neg2 b36) (neg2 b38)

theorem d2244 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 42 ∨ ¬ v 28 ∨ ¬ v 51 ∨ ¬ v 69 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : v 40 := u3x2 h.g4.c633 (neg2 b103) (neg2 b80)
  have b96 : ¬ v 96 := u2x0 h.g13.c2124 (neg2 b103)
  have b26 : ¬ v 26 := u4x0 h.g3.c356 (neg2 b28) (neg2 b40) (neg2 b42)
  have b98 : ¬ v 98 := u4x0 (d2208 v h) b96 (neg2 b51) (neg2 b69)
  exact u3x3 (d2209 v h) (neg2 b103) b26 b98

theorem d2245 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b62 : ¬ v 62 := u2x0 h.g13.c1883 (neg2 b90)
  have b61 : ¬ v 61 := u2x0 h.g13.c1875 (neg2 b90)
  have b60 : v 60 := u4x1 h.g3.c451 b59 b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b96 : ¬ v 96 := u2x0 h.g13.c2123 (neg2 b102)
  have b98 : v 98 := u2x1 (d2210 v h) (neg2 b102)
  exact u4x4 (d2208 v h) (neg2 b98) b96 (neg2 b51) (neg2 b69)

theorem d2249 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 225 ∨ ¬ v 40 ∨ ¬ v 78 ∨ ¬ v 26 ∨ v 96 ∨ ¬ v 60 ∨ ¬ v 69 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b165 : v 165 := u2x1 h.g11.c1547 (neg2 b225)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b20 : v 20 := u3x2 h.g9.c1231 (neg2 b193) (neg2 b165)
  have b38 : v 38 := u3x2 h.g11.c1550 (neg2 b225) (neg2 b150)
  have b24 : ¬ v 24 := u4x0 h.g3.c349 (neg2 b26) (neg2 b38) (neg2 b40)
  have b95 : ¬ v 95 := u3x0 h.g4.c551 (neg2 b78) b24
  have b94 : v 94 := u4x1 h.g4.c531 b93 b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b6 : v 6 := u3x2 h.g4.c543 (neg2 b94) (neg2 b69)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b140 : ¬ v 140 := u5x3 (d2243 v h) (neg2 b225) (neg2 b6) (neg2 b150) (neg2 b3)
  have b12 : ¬ v 12 := u4x1 h.g1.c131 (neg2 b3) (neg2 b15) (neg2 b20)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b189 : ¬ v 189 := u3x0 h.g8.c1186 (neg2 b165) b12
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b14 : v 14 := u3x2 h.g8.c1180 (neg2 b188) (neg2 b135)
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d2250 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 193 ∨ ¬ v 69 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b21 : ¬ v 21 := u6x2 (d2219 v h) (neg2 b94) (neg2 b69) b190 b193 (neg2 b135)
  have b191 : ¬ v 191 := u2x0 h.g8.c1212 (neg2 b70)
  have b192 : ¬ v 192 := u3x0 h.g8.c1225 (neg2 b135) b21
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d2251 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 40 ∨ ¬ v 80 ∨ ¬ v 78 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  exact u4x4 h.g3.c349 (neg2 b24) (neg2 b26) (neg2 b38) (neg2 b40)

theorem d2252 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 217 ∨ v 197 ∨ v 122 ∨ v 132 ∨ v 25 ∨ ¬ v 78 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b121 : ¬ v 121 := u1x0 h.g5.c746 
  have b133 : ¬ v 133 := u1x0 h.g6.c824 
  have b131 : ¬ v 131 := u1x0 h.g6.c808 
  have b123 : ¬ v 123 := u3x0 h.g5.c765 (neg2 b78) b25
  have b214 : ¬ v 214 := u2x0 h.g10.c1445 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b124 : ¬ v 124 := u2x0 h.g5.c768 b87
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b120 : ¬ v 120 := u5x0 h.g5.c744 b121 b122 b123 b124
  have b130 : ¬ v 130 := u5x0 h.g6.c806 b131 b132 b133 b134
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b216 : ¬ v 216 := u2x0 h.g10.c1465 b130
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b215 : v 215 := u5x2 h.g10.c1442 (neg2 b78) b214 b216 b217
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  exact u3x3 h.g10.c1462 (neg2 b215) (neg2 b55) b25

theorem d2253 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 173 ∨ ¬ v 16 ∨ ¬ v 193 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b174 : ¬ v 174 := u1x0 h.g7.c1091 
  have b171 : ¬ v 171 := u1x0 h.g7.c1068 
  have b62 : ¬ v 62 := u2x0 h.g13.c1883 (neg2 b90)
  have b61 : ¬ v 61 := u2x0 h.g13.c1875 (neg2 b90)
  have b60 : v 60 := u4x1 h.g3.c451 b59 b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b172 : v 172 := u5x2 h.g7.c1066 (neg2 b170) b171 b173 b174
  have b21 : v 21 := u3x2 h.g9.c1232 (neg2 b193) (neg2 b170)
  have b13 : v 13 := u3x2 h.g7.c1077 (neg2 b172) (neg2 b51)
  exact u4x4 h.g0.c32 (neg2 b2) (neg2 b13) (neg2 b16) (neg2 b21)

theorem d2255 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 87 ∨ v 122 ∨ v 132 ∨ ¬ v 150 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 25 ∨ ¬ v 78 ∨ ¬ v 90 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b62 : ¬ v 62 := u2x0 h.g13.c1883 (neg2 b90)
  have b61 : ¬ v 61 := u2x0 h.g13.c1875 (neg2 b90)
  have b60 : v 60 := u4x1 h.g3.c451 b59 b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b197 : ¬ v 197 := u5x0 (d2193 v h) (neg2 b145) (neg2 b5) (neg2 b150) (neg2 b2)
  have b217 : v 217 := u8x1 (d2252 v h) b87 b197 b122 b132 b25 (neg2 b78) (neg2 b69)
  have b22 : v 22 := u3x2 h.g10.c1473 (neg2 b217) (neg2 b140)
  have b24 : v 24 := u3x2 h.g11.c1475 (neg2 b217) (neg2 b150)
  exact u4x4 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b22) (neg2 b24)

theorem d2256 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 103 ∨ ¬ v 90 ∨ ¬ v 69 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b224 : ¬ v 224 := u1x0 h.g11.c1540 
  have b139 : ¬ v 139 := u1x0 h.g6.c863 
  have b136 : ¬ v 136 := u1x0 h.g6.c840 
  have b252 : ¬ v 252 := u1x0 h.g12.c1809 
  have b106 : ¬ v 106 := u1x0 h.g4.c653 
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b100 : ¬ v 100 := u2x0 h.g14.c2154 (neg2 b103)
  have b62 : ¬ v 62 := u2x0 h.g13.c1883 (neg2 b90)
  have b61 : ¬ v 61 := u2x0 h.g13.c1875 (neg2 b90)
  have b60 : v 60 := u4x1 h.g3.c451 b59 b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b96 : ¬ v 96 := u2x0 h.g13.c2124 (neg2 b103)
  have b98 : ¬ v 98 := u4x0 (d2208 v h) b96 (neg2 b51) (neg2 b69)
  have b99 : v 99 := u4x2 h.g4.c571 b97 b98 b100
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b250 : ¬ v 250 := u2x0 h.g12.c1788 (neg2 b69)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b40 : v 40 := u3x2 h.g4.c633 (neg2 b103) (neg2 b80)
  have b39 : v 39 := u3x2 h.g4.c593 (neg2 b99) (neg2 b80)
  have b25 : ¬ v 25 := u4x0 h.g3.c352 (neg2 b26) (neg2 b39) (neg2 b40)
  have b95 : ¬ v 95 := u5x0 (d2251 v h) (neg2 b40) (neg2 b80) (neg2 b78) (neg2 b26)
  have b94 : v 94 := u4x1 h.g4.c531 b93 b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b6 : v 6 := u3x2 h.g4.c543 (neg2 b94) (neg2 b69)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b193 : v 193 := u4x1 (d2250 v h) (neg2 b94) (neg2 b69) (neg2 b135)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b225 : ¬ v 225 := u9x1 (d2249 v h) (neg2 b193) (neg2 b40) (neg2 b78) (neg2 b26) b96 (neg2 b60) (neg2 b69) (neg2 b135)
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b223 : v 223 := u5x2 h.g11.c1516 (neg2 b80) b222 b224 b225
  have b57 : v 57 := u2x1 h.g11.c1531 (neg2 b223)
  have b73 : ¬ v 73 := u2x1 h.g11.c1532 (neg2 b223)
  have b132 : ¬ v 132 := u2x0 h.g6.c816 (neg2 b57)
  have b122 : ¬ v 122 := u2x0 h.g5.c753 b73
  have b137 : ¬ v 137 := u2x0 h.g6.c847 b73
  have b138 : v 138 := u5x3 h.g6.c838 (neg2 b135) b136 b137 b139
  have b35 : v 35 := u3x2 h.g6.c860 (neg2 b138) (neg2 b79)
  have b28 : v 28 := u3x2 h.g6.c859 (neg2 b138) (neg2 b78)
  have b42 : ¬ v 42 := u4x3 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b39)
  have b58 : ¬ v 58 := u3x1 h.g11.c1538 (neg2 b223) b42
  have b173 : ¬ v 173 := u3x0 h.g7.c1089 (neg2 b80) b42
  have b251 : ¬ v 251 := u2x0 h.g12.c1800 b58
  have b170 : ¬ v 170 := u5x0 (d2253 v h) b173 (neg2 b16) (neg2 b193) (neg2 b90)
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : ¬ v 87 := u5x0 h.g12.c1785 b250 b251 b252 b253
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b179 : ¬ v 179 := u11x0 (d2255 v h) b87 b122 b132 (neg2 b150) (neg2 b5) (neg2 b6) b25 (neg2 b78) (neg2 b90) (neg2 b69)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b108 : v 108 := u5x3 h.g4.c651 (neg2 b105) b106 b107 b109
  have b22 : v 22 := u3x2 h.g5.c672 (neg2 b108) (neg2 b78)
  have b29 : v 29 := u3x2 h.g5.c673 (neg2 b108) (neg2 b79)
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b28) (neg2 b29) (neg2 b35)

theorem d2257 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 14 ∨ ¬ v 13 ∨ ¬ v 51 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x2 h.g4.c543 (neg2 b94) (neg2 b69)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d2258 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 140 ∨ v 33 ∨ ¬ v 31 ∨ ¬ v 14 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 69 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b218 : ¬ v 218 := u2x0 h.g11.c1482 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b35 : ¬ v 35 := u4x3 h.g1.c183 (neg2 b6) (neg2 b14) (neg2 b31)
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b200 : ¬ v 200 := u3x0 h.g9.c1315 (neg2 b135) b35
  have b220 : ¬ v 220 := u3x0 h.g11.c1508 (neg2 b135) b35
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b221 : ¬ v 221 := u3x0 h.g11.c1510 (neg2 b140) b29
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b219 : v 219 := u5x2 h.g11.c1479 (neg2 b79) b218 b220 b221
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  exact u3x3 h.g11.c1500 (neg2 b219) (neg2 b56) b33

theorem d2259 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 220 ∨ v 200 ∨ ¬ v 140 ∨ v 33 ∨ ¬ v 79 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inl z))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b218 : ¬ v 218 := u2x0 h.g11.c1482 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b221 : ¬ v 221 := u3x0 h.g11.c1510 (neg2 b140) b29
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b219 : v 219 := u5x2 h.g11.c1479 (neg2 b79) b218 b220 b221
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  exact u3x3 h.g11.c1500 (neg2 b219) (neg2 b56) b33

theorem d2260 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 145 ∨ ¬ v 140 ∨ v 33 ∨ ¬ v 37 ∨ ¬ v 36 ∨ ¬ v 79 ∨ ¬ v 69 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b218 : ¬ v 218 := u2x0 h.g11.c1482 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b200 : ¬ v 200 := u3x0 h.g9.c1315 (neg2 b135) b35
  have b220 : ¬ v 220 := u3x0 h.g11.c1508 (neg2 b135) b35
  have b29 : v 29 := u7x0 (d2259 v h) b220 b200 (neg2 b140) b33 (neg2 b79) (neg2 b69)
  have b30 : ¬ v 30 := u4x1 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b221 : ¬ v 221 := u3x0 h.g11.c1511 (neg2 b145) b30
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b219 : v 219 := u5x2 h.g11.c1479 (neg2 b79) b218 b220 b221
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  exact u3x3 h.g11.c1500 (neg2 b219) (neg2 b56) b33

theorem d2261 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 17 ∨ v 33 ∨ ¬ v 18 ∨ ¬ v 31 ∨ ¬ v 77 ∨ v 112 ∨ v 107 ∨ ¬ v 37 ∨ ¬ v 36 ∨ ¬ v 14 ∨ v 118 ∨ v 113 ∨ v 108 ∨ ¬ v 32 ∨ v 177 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 69 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b106 : ¬ v 106 := u1x0 h.g4.c653 
  have b111 : ¬ v 111 := u1x0 h.g5.c684 
  have b116 : ¬ v 116 := u1x0 h.g5.c715 
  have b210 : ¬ v 210 := u2x0 h.g10.c1408 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b109 : ¬ v 109 := u2x0 h.g5.c675 b87
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b119 : ¬ v 119 := u2x0 h.g5.c737 b87
  have b105 : ¬ v 105 := u5x0 h.g4.c651 b106 b107 b108 b109
  have b110 : ¬ v 110 := u5x0 h.g5.c682 b111 b112 b113 b114
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b6 : ¬ v 6 := u9x0 (d2258 v h) (neg2 b140) b33 (neg2 b31) (neg2 b14) (neg2 b79) (neg2 b3) (neg2 b69) (neg2 b135)
  have b117 : ¬ v 117 := u3x0 h.g5.c725 (neg2 b69) b6
  have b150 : ¬ v 150 := u3x1 h.g8.c1183 (neg2 b189) b6
  have b115 : ¬ v 115 := u5x0 h.g5.c713 b116 b117 b118 b119
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b35 : v 35 := u9x0 (d2260 v h) (neg2 b145) (neg2 b140) b33 (neg2 b37) (neg2 b36) (neg2 b79) (neg2 b69) (neg2 b135)
  have b21 : ¬ v 21 := u4x1 h.g2.c270 (neg2 b18) (neg2 b32) (neg2 b35)
  have b212 : ¬ v 212 := u3x0 h.g10.c1434 (neg2 b135) b21
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b15 : v 15 := u3x2 h.g10.c1436 (neg2 b213) (neg2 b140)
  have b16 : v 16 := u3x2 h.g10.c1437 (neg2 b213) (neg2 b145)
  exact u4x4 h.g2.c274 (neg2 b15) (neg2 b16) (neg2 b36) (neg2 b37)

theorem d2262 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 104 ∨ ¬ v 69 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b101 : ¬ v 101 := u1x0 h.g4.c613 
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b139 : ¬ v 139 := u1x0 h.g6.c863 
  have b136 : ¬ v 136 := u1x0 h.g6.c840 
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b252 : ¬ v 252 := u1x0 h.g12.c1809 
  have b174 : ¬ v 174 := u1x0 h.g7.c1091 
  have b171 : ¬ v 171 := u1x0 h.g7.c1068 
  have b250 : ¬ v 250 := u2x0 h.g12.c1788 (neg2 b69)
  have b61 : ¬ v 61 := u2x0 h.g13.c1875 (neg2 b90)
  have b62 : ¬ v 62 := u2x0 h.g13.c1883 (neg2 b90)
  have b102 : ¬ v 102 := u2x0 (d2245 v h) (neg2 b90)
  have b60 : v 60 := u4x1 h.g3.c451 b59 b61 b62
  have b103 : v 103 := u4x2 h.g4.c611 b101 b102 b104
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b96 : ¬ v 96 := u2x0 h.g13.c2124 (neg2 b103)
  have b100 : ¬ v 100 := u2x0 h.g14.c2154 (neg2 b103)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b98 : ¬ v 98 := u4x0 (d2208 v h) b96 (neg2 b51) (neg2 b69)
  have b26 : v 26 := u3x1 (d2209 v h) (neg2 b103) b98
  have b99 : v 99 := u4x2 h.g4.c571 b97 b98 b100
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b80 : ¬ v 80 := u5x0 (d2256 v h) (neg2 b103) (neg2 b90) (neg2 b69) (neg2 b135)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b137 : v 137 := u5x2 h.g6.c838 (neg2 b135) b136 b138 b139
  have b73 : v 73 := u2x1 h.g6.c847 (neg2 b137)
  have b13 : v 13 := u3x2 h.g6.c849 (neg2 b137) (neg2 b51)
  have b14 : v 14 := u3x2 h.g6.c850 (neg2 b137) (neg2 b69)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b13) (neg2 b14)
  have b42 : ¬ v 42 := u4x3 h.g1.c195 (neg2 b3) (neg2 b14) (neg2 b36)
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b112 : ¬ v 112 := u3x0 h.g5.c694 (neg2 b69) b4
  have b172 : ¬ v 172 := u3x0 h.g7.c1082 (neg2 b73) b42
  have b94 : ¬ v 94 := u5x0 (d2257 v h) (neg2 b14) (neg2 b13) (neg2 b51) (neg2 b69)
  have b95 : v 95 := u4x2 h.g4.c531 b93 b94 b96
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b19 : v 19 := u3x2 h.g4.c631 (neg2 b103) (neg2 b77)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b87 : v 87 := u20x0 (d2261 v h) b17 b33 (neg2 b18) (neg2 b31) (neg2 b77) b112 b107 (neg2 b37) (neg2 b36) (neg2 b14) b118 b113 b108 (neg2 b32) b177 (neg2 b79) (neg2 b3) (neg2 b69) (neg2 b135)
  have b253 : v 253 := u5x4 h.g12.c1785 (neg2 b87) b250 b251 b252
  have b170 : v 170 := u2x1 h.g12.c1816 (neg2 b253)
  have b173 : v 173 := u5x3 h.g7.c1066 (neg2 b170) b171 b172 b174
  have b35 : v 35 := u3x2 h.g7.c1088 (neg2 b173) (neg2 b79)
  have b28 : v 28 := u3x2 h.g7.c1087 (neg2 b173) (neg2 b78)
  exact u4x4 h.g3.c330 (neg2 b24) (neg2 b28) (neg2 b31) (neg2 b35)

theorem d2263 (v : Nat → Prop) (h : Inputs v) : v 104 ∨ ¬ v 69 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : ¬ v 104 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b101 : ¬ v 101 := u1x0 h.g4.c613 
  have b89 : ¬ v 89 := u1x0 h.g4.c493 
  have b92 : ¬ v 92 := u1x0 (d2218 v h) 
  have b90 : ¬ v 90 := u4x0 (d2262 v h) b104 (neg2 b69) (neg2 b135)
  have b91 : v 91 := u4x2 h.g4.c491 b89 b90 b92
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : v 103 := u4x2 h.g4.c611 b101 b102 b104
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b96 : ¬ v 96 := u2x0 h.g13.c2124 (neg2 b103)
  have b100 : ¬ v 100 := u2x0 h.g14.c2154 (neg2 b103)
  have b95 : v 95 := u4x2 h.g4.c531 b93 b94 b96
  have b99 : v 99 := u4x2 h.g4.c571 b97 b98 b100
  have b31 : v 31 := u3x2 h.g4.c552 (neg2 b95) (neg2 b79)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  exact u4x4 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b31) (neg2 b32)

theorem d2264 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 31 ∨ ¬ v 103 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b100 : ¬ v 100 := u2x0 h.g14.c2154 (neg2 b103)
  have b96 : ¬ v 96 := u2x0 h.g13.c2124 (neg2 b103)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b95 : v 95 := u4x2 h.g4.c531 b93 b94 b96
  have b99 : v 99 := u4x2 h.g4.c571 b97 b98 b100
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  exact u4x4 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b31) (neg2 b32)

theorem d2267 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 79 ∨ ¬ v 69 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b151 : ¬ v 151 := u1x0 h.g6.c943 
  have b104 : v 104 := u3x0 (d2263 v h) (neg2 b69) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b96 : ¬ v 96 := u3x0 h.g4.c559 (neg2 b86) b31
  have b153 : ¬ v 153 := u3x0 h.g7.c963 (neg2 b79) b31
  have b95 : ¬ v 95 := u3x0 h.g4.c552 (neg2 b79) b31
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b94 : v 94 := u4x1 h.g4.c531 b93 b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b61 : ¬ v 61 := u2x0 h.g13.c1905 (neg2 b94)
  have b62 : ¬ v 62 := u2x0 h.g13.c1913 (neg2 b94)
  have b6 : v 6 := u3x2 h.g4.c543 (neg2 b94) (neg2 b69)
  have b193 : v 193 := u4x1 (d2250 v h) (neg2 b94) (neg2 b69) (neg2 b135)
  have b60 : v 60 := u4x1 h.g3.c451 b59 b61 b62
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b152 : v 152 := u5x2 h.g6.c941 (neg2 b150) b151 b153 b154
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  exact u3x3 h.g6.c954 (neg2 b152) (neg2 b70) b17

theorem d2268 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 31 ∨ ¬ v 79 ∨ ¬ v 86 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b92 : ¬ v 92 := u1x0 (d2218 v h) 
  have b89 : ¬ v 89 := u1x0 h.g4.c493 
  have b141 : ¬ v 141 := u1x0 h.g6.c881 
  have b106 : ¬ v 106 := u1x0 h.g4.c653 
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b61 : ¬ v 61 := u2x0 h.g13.c1905 (neg2 b94)
  have b62 : ¬ v 62 := u2x0 h.g13.c1913 (neg2 b94)
  have b91 : ¬ v 91 := u2x0 h.g13.c1995 (neg2 b94)
  have b6 : v 6 := u3x2 h.g4.c543 (neg2 b94) (neg2 b69)
  have b60 : v 60 := u4x1 h.g3.c451 b59 b61 b62
  have b90 : v 90 := u4x1 h.g4.c491 b89 b91 b92
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b1 : ¬ v 1 := u4x0 h.g0.c22 (neg2 b2) (neg2 b15) (neg2 b16)
  have b108 : ¬ v 108 := u3x0 h.g5.c673 (neg2 b79) b29
  have b143 : ¬ v 143 := u3x0 h.g6.c901 (neg2 b79) b29
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b140 : ¬ v 140 := u5x0 h.g6.c879 b141 b142 b143 b144
  have b105 : ¬ v 105 := u5x0 h.g4.c651 b106 b107 b108 b109
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  exact u4x4 h.g7.c1106 b176 b177 b178 b179

theorem d2269 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ ¬ v 90 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b142 : v 142 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b74 : v 74 := u2x1 h.g6.c888 (neg2 b142)
  have b1 : v 1 := u3x2 h.g6.c890 (neg2 b142) (neg2 b51)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b44 : v 44 := u3x2 h.g4.c507 (neg2 b90) (neg2 b74)
  exact u4x4 h.g0.c106 (neg2 b1) (neg2 b2) (neg2 b43) (neg2 b44)

theorem d2270 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 143 ∨ v 108 ∨ v 109 ∨ v 144 ∨ ¬ v 60 ∨ v 176 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inl z))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b141 : ¬ v 141 := u1x0 h.g6.c881 
  have b106 : ¬ v 106 := u1x0 h.g4.c653 
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b140 : ¬ v 140 := u5x0 h.g6.c879 b141 b142 b143 b144
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b107 : v 107 := u5x2 h.g4.c651 (neg2 b105) b106 b108 b109
  have b73 : v 73 := u2x1 h.g4.c660 (neg2 b107)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  exact u4x4 h.g0.c85 (neg2 b1) (neg2 b2) (neg2 b36) (neg2 b37)

theorem d2271 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 60 ∨ ¬ v 96 ∨ ¬ v 31 ∨ ¬ v 79 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b92 : ¬ v 92 := u1x0 (d2218 v h) 
  have b89 : ¬ v 89 := u1x0 h.g4.c493 
  have b146 : ¬ v 146 := u1x0 h.g6.c912 
  have b111 : ¬ v 111 := u1x0 h.g5.c684 
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u4x3 h.g4.c571 b97 b98 b99
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b144 : ¬ v 144 := u3x0 h.g6.c907 (neg2 b85) b22
  have b109 : ¬ v 109 := u3x0 h.g5.c679 (neg2 b85) b22
  have b108 : ¬ v 108 := u3x0 h.g5.c673 (neg2 b79) b29
  have b143 : ¬ v 143 := u3x0 h.g6.c901 (neg2 b79) b29
  have b90 : ¬ v 90 := u7x0 (d2270 v h) b143 b108 b109 b144 (neg2 b60) b176
  have b91 : v 91 := u4x2 h.g4.c491 b89 b90 b92
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b30 : v 30 := u3x2 h.g4.c512 (neg2 b91) (neg2 b79)
  have b23 : ¬ v 23 := u4x0 h.g2.c322 (neg2 b24) (neg2 b30) (neg2 b31)
  have b4 : ¬ v 4 := u4x0 h.g1.c175 (neg2 b6) (neg2 b30) (neg2 b31)
  have b149 : ¬ v 149 := u3x0 h.g6.c938 (neg2 b85) b23
  have b114 : ¬ v 114 := u3x0 h.g5.c710 (neg2 b85) b23
  have b112 : ¬ v 112 := u3x0 h.g5.c694 (neg2 b69) b4
  have b147 : ¬ v 147 := u3x0 h.g6.c922 (neg2 b69) b4
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b145 : ¬ v 145 := u5x0 h.g6.c910 b146 b147 b148 b149
  have b110 : ¬ v 110 := u5x0 h.g5.c682 b111 b112 b113 b114
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d2272 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 114 ∨ v 149 ∨ ¬ v 76 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b146 : ¬ v 146 := u1x0 h.g6.c912 
  have b111 : ¬ v 111 := u1x0 h.g5.c684 
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b112 : ¬ v 112 := u3x0 h.g5.c694 (neg2 b69) b4
  have b147 : ¬ v 147 := u3x0 h.g6.c922 (neg2 b69) b4
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b145 : ¬ v 145 := u5x0 h.g6.c910 b146 b147 b148 b149
  have b110 : ¬ v 110 := u5x0 h.g5.c682 b111 b112 b113 b114
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d2273 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ v 22 ∨ v 143 ∨ v 144 ∨ v 243 ∨ ¬ v 4 ∨ v 23 ∨ ¬ v 60 ∨ ¬ v 85 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b141 : ¬ v 141 := u1x0 h.g6.c881 
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b242 : ¬ v 242 := u2x0 h.g11.c1714 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b245 : ¬ v 245 := u3x0 h.g12.c1743 (neg2 b145) b23
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b105 : ¬ v 105 := u3x1 h.g12.c1735 (neg2 b244) b22
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b2 : v 2 := u3x2 h.g8.c1137 (neg2 b179) (neg2 b145)
  have b142 : v 142 := u5x2 h.g6.c879 (neg2 b140) b141 b143 b144
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  exact u3x3 h.g6.c890 (neg2 b142) (neg2 b51) b1

theorem d2274 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 4 ∨ v 239 ∨ v 16 ∨ ¬ v 30 ∨ ¬ v 3 ∨ ¬ v 60 ∨ ¬ v 84 ∨ ¬ v 79 ∨ v 238 ∨ ¬ v 256 := by
  apply Classical.byContradiction
  intro rejected
  have b188 : v 188 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b174 : ¬ v 174 := u1x0 h.g7.c1091 
  have b171 : ¬ v 171 := u1x0 h.g7.c1068 
  have b135 : v 135 := u2x1 h.g13.c1846 (neg2 b256)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b14 : v 14 := u3x2 h.g8.c1180 (neg2 b188) (neg2 b135)
  have b44 : v 44 := u3x2 h.g13.c1848 (neg2 b256) (neg2 b110)
  have b240 : ¬ v 240 := u3x0 h.g11.c1699 (neg2 b110) b16
  have b35 : ¬ v 35 := u4x3 h.g1.c179 (neg2 b4) (neg2 b14) (neg2 b30)
  have b43 : ¬ v 43 := u4x2 h.g1.c211 (neg2 b3) (neg2 b4) (neg2 b44)
  have b241 : v 241 := u5x4 h.g11.c1674 (neg2 b84) b238 b239 b240
  have b173 : ¬ v 173 := u3x0 h.g7.c1088 (neg2 b79) b35
  have b74 : ¬ v 74 := u3x1 h.g3.c467 (neg2 b60) b43
  have b170 : v 170 := u2x1 h.g11.c1704 (neg2 b241)
  have b172 : ¬ v 172 := u2x0 h.g7.c1075 b74
  exact u5x5 h.g7.c1066 (neg2 b170) b171 b172 b173 b174

theorem d2275 (v : Nat → Prop) (h : Inputs v) : v 143 ∨ v 144 ∨ ¬ v 240 ∨ ¬ v 145 ∨ v 243 ∨ ¬ v 4 ∨ v 23 ∨ ¬ v 60 ∨ ¬ v 26 ∨ ¬ v 85 ∨ ¬ v 19 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b143 : ¬ v 143 := fun z => rejected (Or.inl z)
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b141 : ¬ v 141 := u1x0 h.g6.c881 
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b22 : v 22 := u10x1 (d2273 v h) (neg2 b145) b143 b144 b243 (neg2 b4) b23 (neg2 b60) (neg2 b85) (neg2 b69)
  have b15 : ¬ v 15 := u4x0 h.g2.c235 (neg2 b19) (neg2 b22) (neg2 b26)
  have b105 : ¬ v 105 := u3x1 h.g11.c1698 (neg2 b240) b15
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b2 : v 2 := u3x2 h.g8.c1137 (neg2 b179) (neg2 b145)
  have b142 : v 142 := u5x2 h.g6.c879 (neg2 b140) b141 b143 b144
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  exact u3x3 h.g6.c890 (neg2 b142) (neg2 b51) b1

theorem d2276 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 60 ∨ ¬ v 96 ∨ ¬ v 79 ∨ ¬ v 69 ∨ ¬ v 256 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b116 : ¬ v 116 := u1x0 h.g5.c715 
  have b151 : ¬ v 151 := u1x0 h.g6.c943 
  have b121 : ¬ v 121 := u1x0 h.g5.c746 
  have b156 : ¬ v 156 := u1x0 h.g7.c974 
  have b135 : v 135 := u2x1 h.g13.c1846 (neg2 b256)
  have b31 : v 31 := u4x0 (d2267 v h) (neg2 b79) (neg2 b69) (neg2 b135)
  have b6 : ¬ v 6 := u6x0 (d2271 v h) (neg2 b60) (neg2 b96) (neg2 b31) (neg2 b79) (neg2 b69)
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b117 : ¬ v 117 := u3x0 h.g5.c725 (neg2 b69) b6
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u4x3 h.g4.c571 b97 b98 b99
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b104 : v 104 := u3x0 (d2263 v h) (neg2 b69) (neg2 b135)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b124 : ¬ v 124 := u3x0 h.g5.c772 (neg2 b85) b25
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b154 : ¬ v 154 := u3x1 (d2236 v h) (neg2 b96) (neg2 b104)
  have b238 : ¬ v 238 := u2x0 h.g11.c1677 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b30 : v 30 := u3x2 h.g4.c512 (neg2 b91) (neg2 b79)
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b153 : ¬ v 153 := u3x0 h.g6.c960 (neg2 b76) b6
  have b23 : ¬ v 23 := u4x0 h.g2.c322 (neg2 b24) (neg2 b30) (neg2 b31)
  have b16 : ¬ v 16 := u4x0 h.g2.c260 (neg2 b18) (neg2 b30) (neg2 b32)
  have b115 : ¬ v 115 := u5x0 h.g5.c713 b116 b117 b118 b119
  have b150 : ¬ v 150 := u5x0 h.g6.c941 b151 b152 b153 b154
  have b149 : ¬ v 149 := u3x0 h.g6.c938 (neg2 b85) b23
  have b114 : ¬ v 114 := u3x0 h.g5.c710 (neg2 b85) b23
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b239 : ¬ v 239 := u3x0 h.g11.c1693 (neg2 b54) b17
  have b4 : v 4 := u5x0 (d2272 v h) b114 b149 (neg2 b76) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g1.c176 (neg2 b4) (neg2 b30) (neg2 b32)
  have b122 : ¬ v 122 := u3x0 h.g5.c756 (neg2 b69) b8
  have b157 : ¬ v 157 := u3x0 h.g7.c984 (neg2 b69) b8
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b120 : ¬ v 120 := u5x0 h.g5.c744 b121 b122 b123 b124
  have b155 : ¬ v 155 := u5x0 h.g7.c972 b156 b157 b158 b159
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b188 : ¬ v 188 := u11x0 (d2274 v h) (neg2 b4) b239 b16 (neg2 b30) (neg2 b3) (neg2 b60) (neg2 b84) (neg2 b79) b238 (neg2 b256)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b241 : ¬ v 241 := u3x0 h.g11.c1706 (neg2 b145) b16
  have b240 : v 240 := u5x3 h.g11.c1674 (neg2 b84) b238 b239 b241
  have b29 : ¬ v 29 := u4x2 h.g1.c169 (neg2 b3) (neg2 b4) (neg2 b30)
  have b143 : ¬ v 143 := u3x0 h.g6.c901 (neg2 b79) b29
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  exact u12x12 (d2275 v h) b143 b144 (neg2 b240) (neg2 b145) b243 (neg2 b4) b23 (neg2 b60) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b69)

theorem d2277 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 90 ∨ ¬ v 60 ∨ ¬ v 79 ∨ ¬ v 86 ∨ v 176 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b108 : ¬ v 108 := u3x0 h.g5.c673 (neg2 b79) b29
  have b143 : ¬ v 143 := u3x0 h.g6.c901 (neg2 b79) b29
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  exact u7x7 (d2270 v h) (neg2 b90) b143 b108 b109 b144 (neg2 b60) b176

theorem d2278 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 149 ∨ v 148 ∨ ¬ v 4 ∨ ¬ v 2 ∨ ¬ v 90 ∨ ¬ v 3 ∨ ¬ v 69 ∨ ¬ v 256 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b146 : ¬ v 146 := u1x0 h.g6.c912 
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b135 : v 135 := u2x1 h.g13.c1846 (neg2 b256)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b43 : v 43 := u3x2 h.g13.c1847 (neg2 b256) (neg2 b105)
  have b14 : ¬ v 14 := u4x3 h.g0.c11 (neg2 b2) (neg2 b13) (neg2 b4)
  have b44 : ¬ v 44 := u4x3 h.g1.c211 (neg2 b3) (neg2 b4) (neg2 b43)
  have b188 : ¬ v 188 := u3x0 h.g8.c1180 (neg2 b135) b14
  have b74 : ¬ v 74 := u3x1 h.g4.c507 (neg2 b90) b44
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b147 : ¬ v 147 := u2x0 h.g6.c919 b74
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  exact u5x5 h.g6.c910 (neg2 b145) b146 b147 b148 b149

theorem d2279 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 90 ∨ ¬ v 60 ∨ ¬ v 79 ∨ ¬ v 69 ∨ ¬ v 256 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b146 : ¬ v 146 := u1x0 h.g6.c912 
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b135 : v 135 := u2x1 h.g13.c1846 (neg2 b256)
  have b104 : v 104 := u3x0 (d2263 v h) (neg2 b69) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b29 : v 29 := u6x0 (d2277 v h) (neg2 b90) (neg2 b60) (neg2 b79) (neg2 b86) b176
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b30 : ¬ v 30 := u4x3 h.g1.c169 (neg2 b3) (neg2 b4) (neg2 b29)
  have b148 : ¬ v 148 := u3x0 h.g6.c932 (neg2 b79) b30
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b178 : ¬ v 178 := u9x0 (d2278 v h) b149 b148 (neg2 b4) (neg2 b2) (neg2 b90) (neg2 b3) (neg2 b69) (neg2 b256)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b147 : v 147 := u5x2 h.g6.c910 (neg2 b145) b146 b148 b149
  have b74 : v 74 := u2x1 h.g6.c919 (neg2 b147)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b44 : v 44 := u3x2 h.g4.c507 (neg2 b90) (neg2 b74)
  exact u4x4 h.g1.c211 (neg2 b3) (neg2 b4) (neg2 b43) (neg2 b44)

theorem d2280 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 147 ∨ v 112 ∨ ¬ v 79 ∨ ¬ v 86 ∨ v 187 ∨ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inl z))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b146 : ¬ v 146 := u1x0 h.g6.c912 
  have b111 : ¬ v 111 := u1x0 h.g5.c684 
  have b148 : ¬ v 148 := u3x0 h.g6.c932 (neg2 b79) b30
  have b113 : ¬ v 113 := u3x0 h.g5.c704 (neg2 b79) b30
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b145 : ¬ v 145 := u5x0 h.g6.c910 b146 b147 b148 b149
  have b110 : ¬ v 110 := u5x0 h.g5.c682 b111 b112 b113 b114
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d2281 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 30 ∨ ¬ v 29 ∨ ¬ v 90 ∨ ¬ v 60 ∨ v 176 ∨ ¬ v 256 := by
  apply Classical.byContradiction
  intro rejected
  have b188 : v 188 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b179 : ¬ v 179 := u4x2 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b188)
  have b44 : v 44 := u3x2 h.g13.c1848 (neg2 b256) (neg2 b110)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b43 : ¬ v 43 := u4x2 h.g3.c400 (neg2 b29) (neg2 b30) (neg2 b44)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  exact u3x3 h.g13.c1847 (neg2 b256) (neg2 b105) b43

theorem d2282 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ v 241 ∨ v 193 ∨ v 16 ∨ v 17 ∨ ¬ v 84 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b238 : ¬ v 238 := u2x0 h.g11.c1677 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b240 : ¬ v 240 := u3x0 h.g11.c1699 (neg2 b110) b16
  have b192 : ¬ v 192 := u3x0 h.g8.c1221 (neg2 b110) b16
  have b239 : v 239 := u5x2 h.g11.c1674 (neg2 b84) b238 b240 b241
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : ¬ v 54 := u3x1 h.g11.c1693 (neg2 b239) b17
  exact u2x2 h.g8.c1211 (neg2 b191) b54

theorem d2283 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 193 ∨ ¬ v 145 ∨ ¬ v 96 ∨ ¬ v 31 ∨ ¬ v 69 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b104 : v 104 := u3x0 (d2263 v h) (neg2 b69) (neg2 b135)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u4x3 h.g4.c571 b97 b98 b99
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b21 : v 21 := u5x0 (d2186 v h) b193 b190 (neg2 b58) (neg2 b135)
  exact u11x11 (d2187 v h) (neg2 b21) (neg2 b145) (neg2 b32) (neg2 b31) (neg2 b24) (neg2 b19) (neg2 b26) (neg2 b18) (neg2 b69) (neg2 b58) (neg2 b135)

theorem d2284 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 140 ∨ ¬ v 145 ∨ ¬ v 90 ∨ ¬ v 60 ∨ v 33 ∨ ¬ v 79 ∨ ¬ v 69 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b139 : ¬ v 139 := u1x0 h.g6.c863 
  have b136 : ¬ v 136 := u1x0 h.g6.c840 
  have b138 : ¬ v 138 := u3x0 h.g6.c860 (neg2 b79) b35
  have b137 : v 137 := u5x2 h.g6.c838 (neg2 b135) b136 b138 b139
  have b73 : v 73 := u2x1 h.g6.c847 (neg2 b137)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  exact u9x9 (d2260 v h) b35 (neg2 b145) (neg2 b140) b33 (neg2 b37) (neg2 b36) (neg2 b79) (neg2 b69) (neg2 b135)

theorem d2285 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 96 ∨ ¬ v 79 ∨ ¬ v 69 ∨ ¬ v 256 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b92 : ¬ v 92 := u1x0 (d2218 v h) 
  have b89 : ¬ v 89 := u1x0 h.g4.c493 
  have b146 : ¬ v 146 := u1x0 h.g6.c912 
  have b141 : ¬ v 141 := u1x0 h.g6.c881 
  have b139 : ¬ v 139 := u1x0 h.g6.c863 
  have b136 : ¬ v 136 := u1x0 h.g6.c840 
  have b135 : v 135 := u2x1 h.g13.c1846 (neg2 b256)
  have b104 : v 104 := u3x0 (d2263 v h) (neg2 b69) (neg2 b135)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u4x3 h.g4.c571 b97 b98 b99
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b31 : v 31 := u4x0 (d2267 v h) (neg2 b79) (neg2 b69) (neg2 b135)
  have b238 : ¬ v 238 := u2x0 h.g11.c1677 (neg2 b69)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b91 : ¬ v 91 := u6x0 (d2276 v h) (neg2 b60) (neg2 b96) (neg2 b79) (neg2 b69) (neg2 b256)
  have b90 : v 90 := u4x1 h.g4.c491 b89 b91 b92
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b29 : v 29 := u6x0 (d2277 v h) (neg2 b90) (neg2 b60) (neg2 b79) (neg2 b86) b176
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b144 : ¬ v 144 := u3x0 h.g6.c906 (neg2 b84) b15
  have b4 : ¬ v 4 := u6x0 (d2279 v h) (neg2 b90) (neg2 b60) (neg2 b79) (neg2 b69) (neg2 b256)
  have b112 : ¬ v 112 := u3x0 h.g5.c694 (neg2 b69) b4
  have b147 : ¬ v 147 := u3x0 h.g6.c922 (neg2 b69) b4
  have b30 : v 30 := u7x0 (d2280 v h) b147 b112 (neg2 b79) (neg2 b86) b187 b186
  have b23 : ¬ v 23 := u4x0 h.g2.c322 (neg2 b24) (neg2 b30) (neg2 b31)
  have b16 : ¬ v 16 := u4x0 h.g2.c260 (neg2 b18) (neg2 b30) (neg2 b32)
  have b149 : ¬ v 149 := u3x0 h.g6.c938 (neg2 b85) b23
  have b188 : ¬ v 188 := u7x0 (d2281 v h) (neg2 b30) (neg2 b29) (neg2 b90) (neg2 b60) b176 (neg2 b256)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b193 : ¬ v 193 := u3x0 h.g9.c1228 (neg2 b145) b16
  have b148 : v 148 := u5x3 h.g6.c910 (neg2 b145) b146 b147 b149
  have b241 : ¬ v 241 := u3x0 h.g11.c1706 (neg2 b145) b16
  have b58 : ¬ v 58 := u7x0 (d2283 v h) b193 (neg2 b145) (neg2 b96) (neg2 b31) (neg2 b69) (neg2 b135)
  have b239 : ¬ v 239 := u2x0 h.g11.c1689 b58
  have b240 : v 240 := u5x3 h.g11.c1674 (neg2 b84) b238 b239 b241
  have b105 : ¬ v 105 := u3x1 h.g11.c1698 (neg2 b240) b15
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b143 : v 143 := u5x3 h.g6.c879 (neg2 b140) b141 b142 b144
  have b35 : v 35 := u9x0 (d2284 v h) (neg2 b140) (neg2 b145) (neg2 b90) (neg2 b60) b33 (neg2 b79) (neg2 b69) (neg2 b135)
  have b13 : ¬ v 13 := u4x1 h.g0.c74 (neg2 b2) (neg2 b30) (neg2 b35)
  have b137 : ¬ v 137 := u3x0 h.g6.c849 (neg2 b51) b13
  have b138 : v 138 := u5x3 h.g6.c838 (neg2 b135) b136 b137 b139
  have b80 : v 80 := u2x1 h.g6.c855 (neg2 b138)
  have b36 : v 36 := u3x2 h.g6.c902 (neg2 b143) (neg2 b80)
  have b37 : v 37 := u3x2 h.g6.c933 (neg2 b148) (neg2 b80)
  exact u4x4 h.g3.c379 (neg2 b29) (neg2 b30) (neg2 b36) (neg2 b37)

theorem d2286 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr z)
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b61 : ¬ v 61 := u2x0 h.g13.c1875 (neg2 b90)
  have b62 : ¬ v 62 := u2x0 h.g13.c1883 (neg2 b90)
  exact u4x4 h.g3.c451 b59 b60 b61 b62

theorem d2287 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 79 ∨ ¬ v 69 ∨ ¬ v 256 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b92 : ¬ v 92 := u1x0 (d2218 v h) 
  have b89 : ¬ v 89 := u1x0 h.g4.c493 
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b135 : v 135 := u2x1 h.g13.c1846 (neg2 b256)
  have b31 : v 31 := u4x0 (d2267 v h) (neg2 b79) (neg2 b69) (neg2 b135)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u4x3 h.g4.c571 b97 b98 b99
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b60 : ¬ v 60 := u5x0 (d2285 v h) (neg2 b96) (neg2 b79) (neg2 b69) (neg2 b256)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u4x2 h.g4.c491 b89 b90 b92
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b30 : v 30 := u3x2 h.g4.c512 (neg2 b91) (neg2 b79)
  have b61 : v 61 := u4x2 h.g3.c451 b59 b60 b62
  have b23 : ¬ v 23 := u4x0 h.g2.c322 (neg2 b24) (neg2 b30) (neg2 b31)
  have b3 : v 3 := u3x2 h.g3.c469 (neg2 b61) (neg2 b76)
  have b29 : v 29 := u3x2 h.g4.c472 (neg2 b61) (neg2 b79)
  have b149 : ¬ v 149 := u3x0 h.g6.c938 (neg2 b85) b23
  have b114 : ¬ v 114 := u3x0 h.g5.c710 (neg2 b85) b23
  have b4 : ¬ v 4 := u4x1 h.g1.c169 (neg2 b3) (neg2 b29) (neg2 b30)
  exact u5x5 (d2272 v h) b4 b114 b149 (neg2 b76) (neg2 b69)

theorem d2288 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 62 ∨ ¬ v 77 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b92 : ¬ v 92 := u1x0 (d2218 v h) 
  have b89 : ¬ v 89 := u1x0 h.g4.c493 
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b61 : v 61 := u4x2 h.g3.c451 b59 b60 b62
  have b91 : v 91 := u4x2 h.g4.c491 b89 b90 b92
  have b29 : v 29 := u3x2 h.g4.c472 (neg2 b61) (neg2 b79)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b30 : v 30 := u3x2 h.g4.c512 (neg2 b91) (neg2 b79)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  exact u4x4 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29) (neg2 b30)

theorem d2289 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 4 ∨ ¬ v 91 ∨ v 98 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b78 : ¬ v 78 := u3x1 h.g4.c511 (neg2 b91) b23
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b100 : v 100 := u4x3 h.g4.c571 b97 b98 b99
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b149 : ¬ v 149 := u3x0 h.g6.c938 (neg2 b85) b23
  have b114 : ¬ v 114 := u3x0 h.g5.c710 (neg2 b85) b23
  exact u5x5 (d2272 v h) b4 b114 b149 (neg2 b76) (neg2 b69)

theorem d2292 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 191 ∨ v 243 ∨ v 24 ∨ v 4 ∨ ¬ v 91 ∨ ¬ v 95 ∨ ¬ v 69 ∨ ¬ v 256 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b146 : ¬ v 146 := u1x0 h.g6.c912 
  have b135 : v 135 := u2x1 h.g13.c1846 (neg2 b256)
  have b104 : v 104 := u3x0 (d2263 v h) (neg2 b69) (neg2 b135)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b78 : ¬ v 78 := u3x1 h.g4.c551 (neg2 b95) b24
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b100 : v 100 := u4x3 h.g4.c571 b97 b98 b99
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b147 : ¬ v 147 := u3x0 h.g6.c922 (neg2 b69) b4
  have b242 : ¬ v 242 := u2x0 h.g11.c1714 (neg2 b69)
  have b207 : ¬ v 207 := u2x0 h.g10.c1384 (neg2 b69)
  have b206 : ¬ v 206 := u2x0 h.g10.c1371 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b192 : ¬ v 192 := u4x3 h.g13.c2001 (neg2 b91) (neg2 b95) (neg2 b189)
  have b209 : ¬ v 209 := u3x0 h.g10.c1400 (neg2 b145) b4
  have b149 : v 149 := u5x4 h.g6.c910 (neg2 b145) b146 b147 b148
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b88 : v 88 := u2x1 h.g6.c934 (neg2 b149)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b245 : ¬ v 245 := u3x0 h.g12.c1744 (neg2 b150) b24
  have b48 : v 48 := u3x2 h.g13.c1852 (neg2 b256) (neg2 b130)
  have b27 : ¬ v 27 := u4x1 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b48)
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  exact u3x3 h.g12.c1740 (neg2 b244) (neg2 b130) b27

theorem d2293 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 79 ∨ ¬ v 69 ∨ ¬ v 256 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b121 : ¬ v 121 := u1x0 h.g5.c746 
  have b156 : ¬ v 156 := u1x0 h.g7.c974 
  have b139 : ¬ v 139 := u1x0 h.g6.c863 
  have b136 : ¬ v 136 := u1x0 h.g6.c840 
  have b168 : ¬ v 168 := u1x0 h.g7.c1052 
  have b166 : ¬ v 166 := u1x0 h.g7.c1036 
  have b135 : v 135 := u2x1 h.g13.c1846 (neg2 b256)
  have b104 : v 104 := u3x0 (d2263 v h) (neg2 b69) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u4x0 (d2267 v h) (neg2 b79) (neg2 b69) (neg2 b135)
  have b94 : ¬ v 94 := u5x0 (d2268 v h) (neg2 b31) (neg2 b79) (neg2 b86) (neg2 b69)
  have b96 : ¬ v 96 := u4x0 (d2287 v h) (neg2 b79) (neg2 b69) (neg2 b256)
  have b95 : v 95 := u4x2 h.g4.c531 b93 b94 b96
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b60 : v 60 := u4x0 (d2288 v h) b62 (neg2 b77) (neg2 b79)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b207 : ¬ v 207 := u2x0 h.g10.c1384 (neg2 b69)
  have b206 : ¬ v 206 := u2x0 h.g10.c1371 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b30 : v 30 := u3x2 h.g4.c512 (neg2 b91) (neg2 b79)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b4 : ¬ v 4 := u4x0 h.g1.c175 (neg2 b6) (neg2 b30) (neg2 b31)
  have b23 : v 23 := u5x0 (d2289 v h) b4 (neg2 b91) b98 (neg2 b69)
  have b24 : ¬ v 24 := u4x1 h.g2.c322 (neg2 b23) (neg2 b30) (neg2 b31)
  have b78 : ¬ v 78 := u3x1 h.g4.c551 (neg2 b95) b24
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b100 : v 100 := u4x3 h.g4.c571 b97 b98 b99
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b18 : ¬ v 18 := u4x1 h.g2.c260 (neg2 b16) (neg2 b30) (neg2 b32)
  have b8 : ¬ v 8 := u4x1 h.g1.c180 (neg2 b6) (neg2 b31) (neg2 b32)
  have b25 : ¬ v 25 := u4x1 h.g2.c323 (neg2 b23) (neg2 b30) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g2.c324 (neg2 b23) (neg2 b26) (neg2 b30)
  have b123 : ¬ v 123 := u3x0 h.g5.c764 (neg2 b77) b18
  have b158 : ¬ v 158 := u3x0 h.g7.c992 (neg2 b77) b18
  have b122 : ¬ v 122 := u3x0 h.g5.c756 (neg2 b69) b8
  have b157 : ¬ v 157 := u3x0 h.g7.c984 (neg2 b69) b8
  have b159 : ¬ v 159 := u3x0 h.g7.c1000 (neg2 b85) b25
  have b124 : ¬ v 124 := u3x0 h.g5.c772 (neg2 b85) b25
  have b120 : ¬ v 120 := u5x0 h.g5.c744 b121 b122 b123 b124
  have b155 : ¬ v 155 := u5x0 h.g7.c972 b156 b157 b158 b159
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b191 : ¬ v 191 := u3x0 h.g8.c1215 (neg2 b55) b18
  have b189 : ¬ v 189 := u9x0 (d2292 v h) b191 b243 b24 b4 (neg2 b91) (neg2 b95) (neg2 b69) (neg2 b256)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b14 : v 14 := u3x2 h.g8.c1180 (neg2 b188) (neg2 b135)
  have b44 : v 44 := u3x2 h.g13.c1848 (neg2 b256) (neg2 b110)
  have b208 : ¬ v 208 := u3x0 h.g10.c1393 (neg2 b110) b4
  have b35 : ¬ v 35 := u4x3 h.g1.c183 (neg2 b6) (neg2 b14) (neg2 b31)
  have b140 : ¬ v 140 := u9x1 (d2258 v h) (neg2 b6) b33 (neg2 b31) (neg2 b14) (neg2 b79) (neg2 b3) (neg2 b69) (neg2 b135)
  have b46 : ¬ v 46 := u4x3 h.g3.c407 (neg2 b30) (neg2 b32) (neg2 b44)
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b138 : ¬ v 138 := u3x0 h.g6.c860 (neg2 b79) b35
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b88 : ¬ v 88 := u3x1 h.g4.c601 (neg2 b100) b46
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b137 : v 137 := u5x2 h.g6.c838 (neg2 b135) b136 b138 b139
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b167 : v 167 := u5x2 h.g7.c1034 (neg2 b165) b166 b168 b169
  have b13 : v 13 := u3x2 h.g6.c849 (neg2 b137) (neg2 b51)
  have b2 : v 2 := u3x2 h.g8.c1130 (neg2 b178) (neg2 b110)
  have b74 : v 74 := u2x1 h.g7.c1043 (neg2 b167)
  have b49 : ¬ v 49 := u4x3 h.g1.c116 (neg2 b2) (neg2 b13) (neg2 b44)
  exact u3x3 h.g6.c854 (neg2 b137) (neg2 b74) b49

theorem d2294 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 140 ∨ ¬ v 45 ∨ ¬ v 115 ∨ v 117 ∨ ¬ v 29 ∨ v 142 ∨ ¬ v 95 ∨ ¬ v 31 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b116 : ¬ v 116 := u1x0 h.g5.c715 
  have b141 : ¬ v 141 := u1x0 h.g6.c881 
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b78 : ¬ v 78 := u3x1 h.g4.c551 (neg2 b95) b24
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b100 : v 100 := u4x3 h.g4.c571 b97 b98 b99
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b119 : ¬ v 119 := u3x0 h.g5.c741 (neg2 b85) b24
  have b46 : ¬ v 46 := u4x3 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b45)
  have b118 : v 118 := u5x3 h.g5.c713 (neg2 b115) b116 b117 b119
  have b88 : ¬ v 88 := u3x1 h.g4.c601 (neg2 b100) b46
  have b17 : v 17 := u3x2 h.g5.c733 (neg2 b118) (neg2 b77)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b15 : ¬ v 15 := u4x0 h.g2.c254 (neg2 b17) (neg2 b29) (neg2 b31)
  have b143 : v 143 := u5x3 h.g6.c879 (neg2 b140) b141 b142 b144
  exact u3x3 h.g6.c899 (neg2 b143) (neg2 b77) b15

theorem d2295 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 24 ∨ ¬ v 140 ∨ ¬ v 21 ∨ ¬ v 145 ∨ ¬ v 90 ∨ ¬ v 60 ∨ ¬ v 77 ∨ ¬ v 79 ∨ ¬ v 69 ∨ ¬ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b141 : ¬ v 141 := u1x0 h.g6.c881 
  have b31 : v 31 := u4x0 (d2267 v h) (neg2 b79) (neg2 b69) (neg2 b135)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b104 : v 104 := u3x0 (d2263 v h) (neg2 b69) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b29 : v 29 := u6x0 (d2277 v h) (neg2 b90) (neg2 b60) (neg2 b79) (neg2 b86) b176
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b144 : ¬ v 144 := u3x0 h.g6.c907 (neg2 b85) b22
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b143 : v 143 := u5x3 h.g6.c879 (neg2 b140) b141 b142 b144
  have b35 : v 35 := u9x0 (d2284 v h) (neg2 b140) (neg2 b145) (neg2 b90) (neg2 b60) b33 (neg2 b79) (neg2 b69) (neg2 b135)
  have b15 : v 15 := u3x2 h.g6.c899 (neg2 b143) (neg2 b77)
  exact u4x4 h.g2.c258 (neg2 b15) (neg2 b21) (neg2 b29) (neg2 b35)

theorem d2296 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 79 ∨ ¬ v 69 ∨ ¬ v 256 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b89 : ¬ v 89 := u1x0 h.g4.c493 
  have b92 : ¬ v 92 := u1x0 (d2218 v h) 
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b135 : v 135 := u2x1 h.g13.c1846 (neg2 b256)
  have b104 : v 104 := u3x0 (d2263 v h) (neg2 b69) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u4x0 (d2267 v h) (neg2 b79) (neg2 b69) (neg2 b135)
  have b94 : ¬ v 94 := u5x0 (d2268 v h) (neg2 b31) (neg2 b79) (neg2 b86) (neg2 b69)
  have b96 : ¬ v 96 := u4x0 (d2287 v h) (neg2 b79) (neg2 b69) (neg2 b256)
  have b95 : v 95 := u4x2 h.g4.c531 b93 b94 b96
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b60 : v 60 := u4x0 (d2288 v h) b62 (neg2 b77) (neg2 b79)
  have b91 : ¬ v 91 := u4x0 (d2293 v h) (neg2 b79) (neg2 b69) (neg2 b256)
  have b90 : v 90 := u4x1 h.g4.c491 b89 b91 b92
  have b29 : v 29 := u6x0 (d2277 v h) (neg2 b90) (neg2 b60) (neg2 b79) (neg2 b86) b176
  have b4 : ¬ v 4 := u6x0 (d2279 v h) (neg2 b90) (neg2 b60) (neg2 b79) (neg2 b69) (neg2 b256)
  have b112 : ¬ v 112 := u3x0 h.g5.c694 (neg2 b69) b4
  have b147 : ¬ v 147 := u3x0 h.g6.c922 (neg2 b69) b4
  have b30 : v 30 := u7x0 (d2280 v h) b147 b112 (neg2 b79) (neg2 b86) b187 b186
  have b188 : ¬ v 188 := u7x0 (d2281 v h) (neg2 b30) (neg2 b29) (neg2 b90) (neg2 b60) b176 (neg2 b256)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b5 : ¬ v 5 := u4x1 h.g0.c70 (neg2 b2) (neg2 b30) (neg2 b31)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g1.c170 (neg2 b3) (neg2 b29) (neg2 b31)
  have b117 : ¬ v 117 := u3x0 h.g5.c725 (neg2 b69) b6
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b21 : v 21 := u3x2 h.g8.c1225 (neg2 b192) (neg2 b135)
  have b178 : ¬ v 178 := u3x0 h.g8.c1131 (neg2 b115) b5
  have b45 : v 45 := u3x2 h.g13.c1849 (neg2 b256) (neg2 b115)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b24 : v 24 := u10x0 (d2294 v h) (neg2 b140) (neg2 b45) (neg2 b115) b117 (neg2 b29) b142 (neg2 b95) (neg2 b31) (neg2 b86)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b85 : ¬ v 85 := u11x0 (d2295 v h) (neg2 b24) (neg2 b140) (neg2 b21) (neg2 b145) (neg2 b90) (neg2 b60) (neg2 b77) (neg2 b79) (neg2 b69) (neg2 b135)
  have b100 : ¬ v 100 := u2x0 h.g4.c595 b85
  have b99 : v 99 := u4x2 h.g4.c571 b97 b98 b100
  have b32 : v 32 := u3x2 h.g4.c592 (neg2 b99) (neg2 b79)
  have b195 : ¬ v 195 := u4x3 h.g13.c2089 (neg2 b95) (neg2 b99) (neg2 b192)
  have b46 : ¬ v 46 := u4x3 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b45)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b120 : ¬ v 120 := u3x1 h.g13.c1850 (neg2 b256) b46
  exact u2x2 h.g9.c1264 (neg2 b196) b120

theorem d2297 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 30 ∨ ¬ v 29 ∨ ¬ v 90 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  exact u4x4 h.g3.c379 (neg2 b29) (neg2 b30) (neg2 b36) (neg2 b37)

theorem d2299 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 69 ∨ ¬ v 256 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b92 : ¬ v 92 := u1x0 (d2218 v h) 
  have b89 : ¬ v 89 := u1x0 h.g4.c493 
  have b139 : ¬ v 139 := u1x0 h.g6.c863 
  have b136 : ¬ v 136 := u1x0 h.g6.c840 
  have b146 : ¬ v 146 := u1x0 h.g6.c912 
  have b133 : ¬ v 133 := u1x0 h.g6.c824 
  have b131 : ¬ v 131 := u1x0 h.g6.c808 
  have b135 : v 135 := u2x1 h.g13.c1846 (neg2 b256)
  have b104 : v 104 := u3x0 (d2263 v h) (neg2 b69) (neg2 b135)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b210 : ¬ v 210 := u2x0 h.g10.c1408 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b31 : v 31 := u4x0 (d2267 v h) (neg2 b79) (neg2 b69) (neg2 b135)
  have b94 : ¬ v 94 := u5x0 (d2268 v h) (neg2 b31) (neg2 b79) (neg2 b86) (neg2 b69)
  have b96 : ¬ v 96 := u4x0 (d2287 v h) (neg2 b79) (neg2 b69) (neg2 b256)
  have b95 : v 95 := u4x2 h.g4.c531 b93 b94 b96
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b60 : v 60 := u4x0 (d2288 v h) b62 (neg2 b77) (neg2 b79)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b91 : ¬ v 91 := u4x0 (d2293 v h) (neg2 b79) (neg2 b69) (neg2 b256)
  have b90 : v 90 := u4x1 h.g4.c491 b89 b91 b92
  have b29 : v 29 := u6x0 (d2277 v h) (neg2 b90) (neg2 b60) (neg2 b79) (neg2 b86) b176
  have b4 : ¬ v 4 := u6x0 (d2279 v h) (neg2 b90) (neg2 b60) (neg2 b79) (neg2 b69) (neg2 b256)
  have b6 : ¬ v 6 := u4x1 h.g1.c170 (neg2 b3) (neg2 b29) (neg2 b31)
  have b112 : ¬ v 112 := u3x0 h.g5.c694 (neg2 b69) b4
  have b147 : ¬ v 147 := u3x0 h.g6.c922 (neg2 b69) b4
  have b30 : v 30 := u7x0 (d2280 v h) b147 b112 (neg2 b79) (neg2 b86) b187 b186
  have b188 : ¬ v 188 := u7x0 (d2281 v h) (neg2 b30) (neg2 b29) (neg2 b90) (neg2 b60) b176 (neg2 b256)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b150 : ¬ v 150 := u3x1 h.g8.c1183 (neg2 b189) b6
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b192 : ¬ v 192 := u4x0 (d2296 v h) (neg2 b79) (neg2 b69) (neg2 b256)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b73 : ¬ v 73 := u5x0 (d2297 v h) (neg2 b30) (neg2 b29) (neg2 b90) (neg2 b60)
  have b132 : ¬ v 132 := u2x0 h.g6.c815 b73
  have b137 : ¬ v 137 := u2x0 h.g6.c847 b73
  have b138 : v 138 := u5x3 h.g6.c838 (neg2 b135) b136 b137 b139
  have b80 : v 80 := u2x1 h.g6.c855 (neg2 b138)
  have b35 : v 35 := u3x2 h.g6.c860 (neg2 b138) (neg2 b79)
  have b21 : v 21 := u3x2 h.g6.c858 (neg2 b138) (neg2 b77)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b17 : ¬ v 17 := u4x0 h.g2.c267 (neg2 b21) (neg2 b31) (neg2 b35)
  have b16 : ¬ v 16 := u4x0 h.g2.c263 (neg2 b21) (neg2 b30) (neg2 b35)
  have b37 : ¬ v 37 := u4x2 h.g3.c385 (neg2 b30) (neg2 b31) (neg2 b38)
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b213 : ¬ v 213 := u3x0 h.g10.c1437 (neg2 b145) b16
  have b148 : ¬ v 148 := u3x0 h.g6.c930 (neg2 b77) b16
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b149 : v 149 := u5x4 h.g6.c910 (neg2 b145) b146 b147 b148
  have b130 : v 130 := u2x1 h.g10.c1428 (neg2 b212)
  have b87 : ¬ v 87 := u3x1 h.g6.c940 (neg2 b149) b37
  have b134 : v 134 := u5x4 h.g6.c806 (neg2 b130) b131 b132 b133
  exact u2x2 h.g6.c831 (neg2 b134) b87

theorem d2315 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 90 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b147 : v 147 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b74 : v 74 := u2x1 h.g6.c919 (neg2 b147)
  have b4 : v 4 := u3x2 h.g6.c922 (neg2 b147) (neg2 b69)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b44 : v 44 := u3x2 h.g4.c507 (neg2 b90) (neg2 b74)
  exact u4x4 h.g1.c211 (neg2 b3) (neg2 b4) (neg2 b43) (neg2 b44)

theorem d2317 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 95 ∨ ¬ v 148 ∨ ¬ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b148 : v 148 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b37 : v 37 := u3x2 h.g6.c933 (neg2 b148) (neg2 b80)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  exact u4x4 h.g3.c427 (neg2 b37) (neg2 b38) (neg2 b44) (neg2 b45)

theorem d2319 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 12 ∨ ¬ v 134 ∨ ¬ v 109 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b134 : v 134 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : v 29 := u3x2 h.g5.c680 (neg2 b109) (neg2 b86)
  have b34 : v 34 := u3x2 h.g6.c836 (neg2 b134) (neg2 b86)
  exact u4x4 h.g1.c173 (neg2 b3) (neg2 b12) (neg2 b29) (neg2 b34)

theorem d2321 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 153 ∨ v 152 ∨ v 117 ∨ v 118 ∨ ¬ v 45 ∨ v 163 ∨ v 128 ∨ v 162 ∨ v 127 ∨ ¬ v 47 ∨ ¬ v 43 ∨ ¬ v 86 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b126 : ¬ v 126 := u1x0 h.g5.c777 
  have b161 : ¬ v 161 := u1x0 h.g7.c1005 
  have b151 : ¬ v 151 := u1x0 h.g6.c943 
  have b116 : ¬ v 116 := u1x0 h.g5.c715 
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b33 : ¬ v 33 := u4x1 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b31 : ¬ v 31 := u4x1 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b164 : ¬ v 164 := u3x0 h.g7.c1032 (neg2 b86) b33
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b125 : ¬ v 125 := u5x0 h.g5.c775 b126 b127 b128 b129
  have b160 : ¬ v 160 := u5x0 h.g7.c1003 b161 b162 b163 b164
  have b150 : ¬ v 150 := u5x0 h.g6.c941 b151 b152 b153 b154
  have b115 : ¬ v 115 := u5x0 h.g5.c713 b116 b117 b118 b119
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : ¬ v 54 := u3x1 h.g9.c1305 (neg2 b199) b31
  exact u2x2 h.g8.c1211 (neg2 b191) b54

theorem d2322 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 108 ∨ v 143 ∨ ¬ v 86 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inl z))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  exact u7x7 (d2270 v h) (neg2 b90) b143 b108 b109 b144 (neg2 b60) b176

theorem d2323 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 77 ∨ ¬ v 148 ∨ ¬ v 74 ∨ ¬ v 104 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b148 : v 148 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b44 : v 44 := u3x2 h.g4.c507 (neg2 b90) (neg2 b74)
  have b16 : v 16 := u3x2 h.g6.c930 (neg2 b148) (neg2 b77)
  have b15 : ¬ v 15 := u4x0 h.g2.c295 (neg2 b16) (neg2 b43) (neg2 b44)
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b29 : v 29 := u5x0 (d2322 v h) b108 b143 (neg2 b86) (neg2 b90)
  have b70 : ¬ v 70 := u3x1 h.g3.c463 (neg2 b60) b15
  have b94 : ¬ v 94 := u2x0 h.g4.c540 b70
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c214 (neg2 b3) (neg2 b43) (neg2 b47)
  have b19 : ¬ v 19 := u4x1 h.g2.c303 (neg2 b16) (neg2 b44) (neg2 b47)
  have b127 : ¬ v 127 := u3x0 h.g5.c787 (neg2 b69) b10
  have b162 : ¬ v 162 := u3x0 h.g7.c1015 (neg2 b69) b10
  have b84 : ¬ v 84 := u3x1 h.g4.c638 (neg2 b104) b19
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  have b96 : ¬ v 96 := u2x0 h.g4.c555 b84
  have b95 : v 95 := u4x2 h.g4.c531 b93 b94 b96
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b80 : ¬ v 80 := u4x0 (d2317 v h) (neg2 b95) (neg2 b148) (neg2 b44)
  have b6 : ¬ v 6 := u4x1 h.g1.c212 (neg2 b3) (neg2 b43) (neg2 b45)
  have b17 : ¬ v 17 := u4x1 h.g2.c301 (neg2 b16) (neg2 b44) (neg2 b45)
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b117 : ¬ v 117 := u3x0 h.g5.c725 (neg2 b69) b6
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b153 : ¬ v 153 := u3x0 h.g6.c961 (neg2 b77) b17
  exact u14x14 (d2321 v h) (neg2 b29) b153 b152 b117 b118 (neg2 b45) b163 b128 b162 b127 (neg2 b47) (neg2 b43) (neg2 b86) (neg2 b69)

theorem d2324 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 148 ∨ ¬ v 74 ∨ ¬ v 104 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b148 : v 148 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b229 : ¬ v 229 := u1x0 h.g11.c1585 
  have b141 : ¬ v 141 := u1x0 h.g6.c881 
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b133 : ¬ v 133 := u1x0 h.g6.c824 
  have b131 : ¬ v 131 := u1x0 h.g6.c808 
  have b151 : ¬ v 151 := u1x0 h.g6.c943 
  have b168 : ¬ v 168 := u1x0 h.g7.c1052 
  have b166 : ¬ v 166 := u1x0 h.g7.c1036 
  have b227 : ¬ v 227 := u2x0 h.g11.c1570 (neg2 b74)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b226 : ¬ v 226 := u2x0 h.g11.c1557 (neg2 b69)
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b228 : v 228 := u5x3 h.g11.c1554 (neg2 b81) b226 b227 b229
  have b130 : v 130 := u2x1 h.g11.c1577 (neg2 b228)
  have b44 : v 44 := u3x2 h.g4.c507 (neg2 b90) (neg2 b74)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b210 : ¬ v 210 := u2x0 h.g10.c1408 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b16 : v 16 := u3x2 h.g6.c930 (neg2 b148) (neg2 b77)
  have b15 : ¬ v 15 := u4x0 h.g2.c295 (neg2 b16) (neg2 b43) (neg2 b44)
  have b70 : ¬ v 70 := u3x1 h.g3.c463 (neg2 b60) b15
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b94 : ¬ v 94 := u2x0 h.g4.c540 b70
  have b47 : ¬ v 47 := u6x0 (d2323 v h) (neg2 b77) (neg2 b148) (neg2 b74) (neg2 b104) (neg2 b90)
  have b88 : ¬ v 88 := u3x1 h.g4.c641 (neg2 b104) b47
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b154 : ¬ v 154 := u2x0 h.g7.c965 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b140 : ¬ v 140 := u5x0 h.g6.c879 b141 b142 b143 b144
  have b109 : v 109 := u7x3 (d2270 v h) (neg2 b90) b143 b108 b144 (neg2 b60) b176
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b84 : ¬ v 84 := u3x1 h.g5.c678 (neg2 b109) b15
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b96 : ¬ v 96 := u2x0 h.g4.c555 b84
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b11 : v 11 := u3x2 h.g8.c1134 (neg2 b178) (neg2 b130)
  have b95 : v 95 := u4x2 h.g4.c531 b93 b94 b96
  have b212 : ¬ v 212 := u3x0 h.g10.c1429 (neg2 b105) b15
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b48 : ¬ v 48 := u4x3 h.g1.c115 (neg2 b2) (neg2 b11) (neg2 b44)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b132 : ¬ v 132 := u3x0 h.g6.c822 (neg2 b74) b48
  have b6 : ¬ v 6 := u4x1 h.g1.c212 (neg2 b3) (neg2 b43) (neg2 b45)
  have b17 : ¬ v 17 := u4x1 h.g2.c301 (neg2 b16) (neg2 b44) (neg2 b45)
  have b134 : v 134 := u5x4 h.g6.c806 (neg2 b130) b131 b132 b133
  have b152 : ¬ v 152 := u3x0 h.g6.c953 (neg2 b69) b6
  have b153 : ¬ v 153 := u3x0 h.g6.c961 (neg2 b77) b17
  have b12 : ¬ v 12 := u5x1 (d2319 v h) (neg2 b86) (neg2 b134) (neg2 b109) (neg2 b3)
  have b150 : ¬ v 150 := u5x0 h.g6.c941 b151 b152 b153 b154
  have b167 : ¬ v 167 := u3x0 h.g7.c1046 (neg2 b69) b12
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b165 : ¬ v 165 := u5x0 h.g7.c1034 b166 b167 b168 b169
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b213 : ¬ v 213 := u2x0 h.g10.c1435 b165
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  exact u3x3 h.g10.c1424 (neg2 b211) (neg2 b54) b17

theorem d2326 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 26 ∨ ¬ v 85 ∨ ¬ v 19 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b134 : v 134 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : v 20 := u3x2 h.g6.c834 (neg2 b134) (neg2 b84)
  have b27 : v 27 := u3x2 h.g6.c835 (neg2 b134) (neg2 b85)
  exact u4x4 h.g2.c250 (neg2 b19) (neg2 b20) (neg2 b26) (neg2 b27)

theorem d2327 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 74 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b44 : v 44 := u3x2 h.g4.c507 (neg2 b90) (neg2 b74)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b11 : v 11 := u3x2 h.g6.c817 (neg2 b132) (neg2 b51)
  have b48 : v 48 := u3x2 h.g6.c822 (neg2 b132) (neg2 b74)
  exact u4x4 h.g1.c115 (neg2 b2) (neg2 b11) (neg2 b44) (neg2 b48)

theorem d2329 (v : Nat → Prop) (h : Inputs v) : v 241 ∨ v 239 ∨ ¬ v 110 ∨ ¬ v 105 ∨ ¬ v 44 ∨ v 193 ∨ v 17 ∨ ¬ v 84 ∨ ¬ v 43 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : ¬ v 241 := fun z => rejected (Or.inl z)
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b238 : ¬ v 238 := u2x0 h.g11.c1677 (neg2 b69)
  have b240 : v 240 := u5x3 h.g11.c1674 (neg2 b84) b238 b239 b241
  have b16 : v 16 := u7x3 (d2282 v h) (neg2 b110) b241 b193 b17 (neg2 b84) (neg2 b69)
  have b15 : v 15 := u3x2 h.g11.c1698 (neg2 b240) (neg2 b105)
  exact u4x4 h.g2.c295 (neg2 b15) (neg2 b16) (neg2 b43) (neg2 b44)

theorem d2330 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 241 ∨ ¬ v 191 ∨ ¬ v 80 ∨ v 222 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b191 : v 191 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b224 : ¬ v 224 := u1x0 h.g11.c1540 
  have b57 : ¬ v 57 := u3x1 h.g8.c1217 (neg2 b191) b20
  have b165 : ¬ v 165 := u3x1 h.g11.c1710 (neg2 b241) b20
  have b223 : ¬ v 223 := u2x0 h.g11.c1531 b57
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  exact u5x5 h.g11.c1516 (neg2 b80) b222 b223 b224 b225

theorem d2331 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 193 ∨ v 22 ∨ v 17 ∨ v 25 ∨ ¬ v 26 ∨ ¬ v 85 ∨ v 29 ∨ ¬ v 19 ∨ ¬ v 84 ∨ ¬ v 45 ∨ ¬ v 43 ∨ v 88 ∨ ¬ v 86 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b133 : ¬ v 133 := u1x0 h.g6.c824 
  have b131 : ¬ v 131 := u1x0 h.g6.c808 
  have b229 : ¬ v 229 := u1x0 h.g11.c1585 
  have b141 : ¬ v 141 := u1x0 h.g6.c881 
  have b146 : ¬ v 146 := u1x0 h.g6.c912 
  have b174 : ¬ v 174 := u1x0 h.g7.c1091 
  have b171 : ¬ v 171 := u1x0 h.g7.c1068 
  have b224 : ¬ v 224 := u1x0 h.g11.c1540 
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b242 : ¬ v 242 := u2x0 h.g11.c1714 (neg2 b69)
  have b226 : ¬ v 226 := u2x0 h.g11.c1557 (neg2 b69)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b44 : v 44 := u3x2 h.g4.c507 (neg2 b90) (neg2 b74)
  have b227 : ¬ v 227 := u2x0 h.g11.c1570 (neg2 b74)
  have b5 : ¬ v 5 := u4x1 h.g1.c112 (neg2 b2) (neg2 b44) (neg2 b45)
  have b132 : ¬ v 132 := u3x0 (d2327 v h) (neg2 b74) (neg2 b90)
  have b130 : ¬ v 130 := u5x0 h.g6.c806 b131 b132 b133 b134
  have b228 : ¬ v 228 := u2x0 h.g11.c1577 b130
  have b81 : ¬ v 81 := u5x0 h.g11.c1554 b226 b227 b228 b229
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b148 : ¬ v 148 := u2x0 h.g6.c927 b81
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  have b140 : ¬ v 140 := u5x0 h.g6.c879 b141 b142 b143 b144
  have b108 : v 108 := u5x1 (d2322 v h) b29 b143 (neg2 b86) (neg2 b90)
  have b145 : ¬ v 145 := u5x0 h.g6.c910 b146 b147 b148 b149
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b115 : ¬ v 115 := u3x1 h.g8.c1131 (neg2 b178) b5
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b239 : ¬ v 239 := u3x0 h.g11.c1693 (neg2 b54) b17
  have b241 : v 241 := u10x0 (d2329 v h) b239 (neg2 b110) (neg2 b105) (neg2 b44) b193 b17 (neg2 b84) (neg2 b43) (neg2 b69)
  have b170 : v 170 := u2x1 h.g11.c1704 (neg2 b241)
  have b172 : v 172 := u5x2 h.g7.c1066 (neg2 b170) b171 b173 b174
  have b58 : ¬ v 58 := u2x1 h.g7.c1076 (neg2 b172)
  have b243 : ¬ v 243 := u2x0 h.g12.c1726 b58
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b155 : ¬ v 155 := u3x1 h.g12.c1745 (neg2 b245) b25
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b20 : v 20 := u5x0 (d2330 v h) (neg2 b241) (neg2 b191) (neg2 b80) b222
  have b27 : ¬ v 27 := u4x3 h.g2.c250 (neg2 b19) (neg2 b20) (neg2 b26)
  have b165 : ¬ v 165 := u3x1 h.g12.c1747 (neg2 b245) b27
  have b57 : ¬ v 57 := u3x1 h.g9.c1262 (neg2 b195) b27
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b223 : ¬ v 223 := u2x0 h.g11.c1531 b57
  exact u5x5 h.g11.c1516 (neg2 b80) b222 b223 b224 b225

theorem d2332 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 244 ∨ v 196 ∨ v 27 ∨ v 25 ∨ ¬ v 85 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b242 : ¬ v 242 := u2x0 h.g11.c1714 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g12.c1733 (neg2 b57) b27
  have b195 : ¬ v 195 := u3x0 h.g9.c1262 (neg2 b57) b27
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b155 : ¬ v 155 := u3x1 h.g12.c1745 (neg2 b245) b25
  exact u2x2 h.g9.c1271 (neg2 b197) b155

theorem d2333 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b73 : v 73 := u2x1 h.g4.c660 (neg2 b107)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b37 : v 37 := u3x2 h.g4.c506 (neg2 b90) (neg2 b73)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  exact u4x4 h.g0.c85 (neg2 b1) (neg2 b2) (neg2 b36) (neg2 b37)

theorem d2334 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 27 ∨ v 225 ∨ v 22 ∨ v 25 ∨ v 109 ∨ ¬ v 85 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u1x0 h.g4.c653 
  have b224 : ¬ v 224 := u1x0 h.g11.c1540 
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b108 : v 108 := u5x3 h.g4.c651 (neg2 b105) b106 b107 b109
  have b57 : ¬ v 57 := u7x0 (d2332 v h) b244 b196 b27 b25 (neg2 b85) (neg2 b69)
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b223 : ¬ v 223 := u2x0 h.g11.c1531 b57
  exact u5x5 h.g11.c1516 (neg2 b80) b222 b223 b224 b225

theorem d2336 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 245 ∨ v 197 ∨ v 27 ∨ v 25 ∨ ¬ v 85 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b242 : ¬ v 242 := u2x0 h.g11.c1714 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g12.c1733 (neg2 b57) b27
  have b195 : ¬ v 195 := u3x0 h.g9.c1262 (neg2 b57) b27
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b120 : ¬ v 120 := u3x1 h.g12.c1738 (neg2 b244) b25
  exact u2x2 h.g9.c1264 (neg2 b196) b120

theorem d2337 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 225 ∨ v 22 ∨ v 25 ∨ v 109 ∨ ¬ v 85 ∨ v 144 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b141 : ¬ v 141 := u1x0 h.g6.c881 
  have b229 : ¬ v 229 := u1x0 h.g11.c1585 
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b242 : ¬ v 242 := u2x0 h.g11.c1714 (neg2 b69)
  have b226 : ¬ v 226 := u2x0 h.g11.c1557 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g9.c1244 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b105 : ¬ v 105 := u8x0 (d2334 v h) b27 b225 b22 b25 b109 (neg2 b85) (neg2 b90)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b143 : v 143 := u5x3 h.g6.c879 (neg2 b140) b141 b142 b144
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b245 : ¬ v 245 := u3x0 h.g12.c1742 (neg2 b140) b22
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b57 : ¬ v 57 := u7x0 (d2336 v h) b245 b197 b27 b25 (neg2 b85) (neg2 b69)
  have b227 : ¬ v 227 := u2x0 h.g11.c1569 b57
  have b228 : v 228 := u5x3 h.g11.c1554 (neg2 b81) b226 b227 b229
  have b130 : v 130 := u2x1 h.g11.c1577 (neg2 b228)
  have b244 : ¬ v 244 := u3x0 h.g12.c1740 (neg2 b130) b27
  have b196 : ¬ v 196 := u3x0 h.g9.c1269 (neg2 b130) b27
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : ¬ v 55 := u3x1 h.g12.c1731 (neg2 b243) b25
  exact u2x2 h.g9.c1256 (neg2 b195) b55

theorem d2338 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 34 ∨ v 225 ∨ v 33 ∨ v 29 ∨ ¬ v 86 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b224 : ¬ v 224 := u1x0 h.g11.c1540 
  have b106 : ¬ v 106 := u1x0 h.g4.c653 
  have b229 : ¬ v 229 := u1x0 h.g11.c1585 
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b246 : ¬ v 246 := u2x0 h.g12.c1751 (neg2 b69)
  have b226 : ¬ v 226 := u2x0 h.g11.c1557 (neg2 b69)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b223 : ¬ v 223 := u2x0 h.g11.c1531 b57
  have b227 : ¬ v 227 := u2x0 h.g11.c1569 b57
  have b80 : ¬ v 80 := u5x0 h.g11.c1516 b222 b223 b224 b225
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b143 : v 143 := u5x2 (d2322 v h) b29 b108 (neg2 b86) (neg2 b90)
  have b105 : ¬ v 105 := u5x0 h.g4.c651 b106 b107 b108 b109
  have b81 : v 81 := u2x1 h.g6.c896 (neg2 b143)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b228 : v 228 := u5x3 h.g11.c1554 (neg2 b81) b226 b227 b229
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b130 : v 130 := u2x1 h.g11.c1577 (neg2 b228)
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b200 : ¬ v 200 := u3x0 h.g9.c1314 (neg2 b130) b34
  have b248 : ¬ v 248 := u3x0 h.g12.c1777 (neg2 b130) b34
  have b201 : ¬ v 201 := u3x0 h.g9.c1317 (neg2 b140) b29
  have b249 : ¬ v 249 := u3x0 h.g12.c1779 (neg2 b140) b29
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  exact u3x3 h.g12.c1769 (neg2 b247) (neg2 b56) b33

theorem d2339 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 19 ∨ ¬ v 31 ∨ ¬ v 84 ∨ ¬ v 45 ∨ ¬ v 43 ∨ v 88 ∨ v 47 ∨ ¬ v 86 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : ¬ v 193 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b168 : ¬ v 168 := u1x0 h.g7.c1052 
  have b166 : ¬ v 166 := u1x0 h.g7.c1036 
  have b116 : ¬ v 116 := u1x0 h.g5.c715 
  have b224 : ¬ v 224 := u1x0 h.g11.c1540 
  have b146 : ¬ v 146 := u1x0 h.g6.c912 
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b22 : ¬ v 22 := u4x0 h.g3.c359 (neg2 b24) (neg2 b43) (neg2 b45)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b29 : ¬ v 29 := u4x0 h.g3.c401 (neg2 b31) (neg2 b43) (neg2 b45)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g1.c212 (neg2 b3) (neg2 b43) (neg2 b45)
  have b117 : ¬ v 117 := u3x0 h.g5.c725 (neg2 b69) b6
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b238 : ¬ v 238 := u2x0 h.g11.c1677 (neg2 b69)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1199 (neg2 b69)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1154 (neg2 b69)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b74 : ¬ v 74 := u15x0 (d2331 v h) b193 b22 b17 b25 (neg2 b26) (neg2 b85) b29 (neg2 b19) (neg2 b84) (neg2 b45) (neg2 b43) b88 (neg2 b86) (neg2 b90)
  have b167 : ¬ v 167 := u2x0 h.g7.c1043 b74
  have b165 : ¬ v 165 := u5x0 h.g7.c1034 b166 b167 b168 b169
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b27 : v 27 := u8x0 (d2337 v h) b225 b22 b25 b109 (neg2 b85) b144 (neg2 b90)
  have b34 : ¬ v 34 := u4x3 h.g2.c329 (neg2 b24) (neg2 b27) (neg2 b31)
  have b20 : ¬ v 20 := u4x1 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b27)
  have b57 : v 57 := u7x0 (d2338 v h) b34 b225 b33 b29 (neg2 b86) (neg2 b90)
  have b239 : ¬ v 239 := u3x0 h.g11.c1696 (neg2 b57) b20
  have b191 : ¬ v 191 := u3x0 h.g8.c1217 (neg2 b57) b20
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b118 : v 118 := u5x3 h.g5.c713 (neg2 b115) b116 b117 b119
  have b188 : ¬ v 188 := u3x0 h.g8.c1176 (neg2 b115) b6
  have b240 : ¬ v 240 := u3x0 h.g11.c1700 (neg2 b115) b17
  have b80 : v 80 := u2x1 h.g5.c730 (neg2 b118)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b241 : v 241 := u5x4 h.g11.c1674 (neg2 b84) b238 b239 b240
  have b223 : v 223 := u5x2 h.g11.c1516 (neg2 b80) b222 b224 b225
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b16 : v 16 := u3x2 h.g11.c1706 (neg2 b241) (neg2 b145)
  have b148 : v 148 := u5x3 h.g6.c910 (neg2 b145) b146 b147 b149
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b81 : v 81 := u2x1 h.g6.c927 (neg2 b148)
  have b37 : v 37 := u3x2 h.g6.c933 (neg2 b148) (neg2 b80)
  have b201 : ¬ v 201 := u3x0 h.g9.c1318 (neg2 b145) b30
  have b128 : ¬ v 128 := u3x0 h.g6.c798 (neg2 b81) b47
  have b40 : ¬ v 40 := u4x3 h.g2.c282 (neg2 b16) (neg2 b19) (neg2 b37)
  exact u6x6 (d2229 v h) (neg2 b223) b201 b128 b198 b129 b40

theorem d2341 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 155 ∨ ¬ v 26 ∨ ¬ v 160 ∨ ¬ v 18 ∨ ¬ v 80 ∨ ¬ v 24 ∨ ¬ v 19 ∨ ¬ v 31 ∨ ¬ v 32 ∨ v 88 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b156 : ¬ v 156 := u1x0 h.g7.c974 
  have b161 : ¬ v 161 := u1x0 h.g7.c1005 
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b39 : ¬ v 39 := u4x3 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b38)
  have b40 : ¬ v 40 := u4x3 h.g3.c349 (neg2 b24) (neg2 b26) (neg2 b38)
  have b158 : ¬ v 158 := u3x0 h.g7.c995 (neg2 b80) b39
  have b163 : ¬ v 163 := u3x0 h.g7.c1026 (neg2 b80) b40
  have b157 : v 157 := u5x2 h.g7.c972 (neg2 b155) b156 b158 b159
  have b162 : v 162 := u5x2 h.g7.c1003 (neg2 b160) b161 b163 b164
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b9 : v 9 := u3x2 h.g7.c1014 (neg2 b162) (neg2 b51)
  exact u4x4 h.g0.c37 (neg2 b7) (neg2 b9) (neg2 b18) (neg2 b19)

theorem d2342 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 150 ∨ ¬ v 85 ∨ ¬ v 247 ∨ ¬ v 80 ∨ v 109 ∨ v 25 ∨ ¬ v 24 ∨ ¬ v 31 ∨ v 88 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b151 : ¬ v 151 := u1x0 h.g6.c943 
  have b224 : ¬ v 224 := u1x0 h.g11.c1540 
  have b154 : ¬ v 154 := u2x0 h.g7.c965 b88
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b153 : ¬ v 153 := u3x0 h.g7.c964 (neg2 b80) b38
  have b225 : ¬ v 225 := u3x0 h.g11.c1550 (neg2 b150) b38
  have b152 : v 152 := u5x2 h.g6.c941 (neg2 b150) b151 b153 b154
  have b223 : v 223 := u5x2 h.g11.c1516 (neg2 b80) b222 b224 b225
  have b6 : v 6 := u3x2 h.g6.c953 (neg2 b152) (neg2 b69)
  have b57 : v 57 := u2x1 h.g11.c1531 (neg2 b223)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b34 : v 34 := u3x2 h.g12.c1770 (neg2 b247) (neg2 b57)
  have b27 : v 27 := u8x0 (d2337 v h) b225 b22 b25 b109 (neg2 b85) b144 (neg2 b90)
  exact u4x4 h.g2.c329 (neg2 b24) (neg2 b27) (neg2 b31) (neg2 b34)

theorem d2343 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 26 ∨ ¬ v 85 ∨ ¬ v 247 ∨ ¬ v 160 ∨ ¬ v 80 ∨ v 109 ∨ v 25 ∨ ¬ v 24 ∨ ¬ v 31 ∨ v 88 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b161 : ¬ v 161 := u1x0 h.g7.c1005 
  have b224 : ¬ v 224 := u1x0 h.g11.c1540 
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b222 : ¬ v 222 := u2x0 h.g11.c1519 (neg2 b69)
  have b163 : ¬ v 163 := u3x0 h.g7.c1026 (neg2 b80) b40
  have b225 : ¬ v 225 := u3x0 h.g11.c1552 (neg2 b160) b40
  have b162 : v 162 := u5x2 h.g7.c1003 (neg2 b160) b161 b163 b164
  have b223 : v 223 := u5x2 h.g11.c1516 (neg2 b80) b222 b224 b225
  have b10 : v 10 := u3x2 h.g7.c1015 (neg2 b162) (neg2 b69)
  have b57 : v 57 := u2x1 h.g11.c1531 (neg2 b223)
  have b22 : ¬ v 22 := u4x2 h.g1.c151 (neg2 b3) (neg2 b10) (neg2 b26)
  have b34 : v 34 := u3x2 h.g12.c1770 (neg2 b247) (neg2 b57)
  have b27 : v 27 := u8x0 (d2337 v h) b225 b22 b25 b109 (neg2 b85) b144 (neg2 b90)
  exact u4x4 h.g2.c329 (neg2 b24) (neg2 b27) (neg2 b31) (neg2 b34)

theorem d2344 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 57 ∨ v 29 ∨ v 249 ∨ v 33 ∨ ¬ v 86 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b246 : ¬ v 246 := u2x0 h.g12.c1751 (neg2 b69)
  have b198 : ¬ v 198 := u2x0 h.g9.c1289 (neg2 b69)
  have b176 : ¬ v 176 := u2x0 h.g7.c1109 (neg2 b69)
  have b247 : ¬ v 247 := u3x0 h.g12.c1770 (neg2 b57) b34
  have b199 : ¬ v 199 := u3x0 h.g9.c1307 (neg2 b57) b34
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b125 : ¬ v 125 := u3x1 h.g12.c1776 (neg2 b248) b33
  have b105 : ¬ v 105 := u3x1 h.g12.c1772 (neg2 b248) b29
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : ¬ v 140 := u3x1 h.g9.c1317 (neg2 b201) b29
  exact u2x2 h.g8.c1136 (neg2 b179) b140

theorem d2355 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 170 ∨ v 256 ∨ ¬ v 95 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 104 ∨ v 254 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b257 : ¬ v 257 := u1x0 h.g13.c1854 
  have b174 : ¬ v 174 := u1x0 h.g7.c1091 
  have b171 : ¬ v 171 := u1x0 h.g7.c1068 
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b255 : v 255 := u5x2 h.g12.c1823 (neg2 b88) b254 b256 b257
  have b45 : ¬ v 45 := u4x2 h.g3.c370 (neg2 b24) (neg2 b26) (neg2 b47)
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b81 : ¬ v 81 := u3x1 h.g4.c554 (neg2 b95) b45
  have b172 : ¬ v 172 := u2x0 h.g7.c1076 (neg2 b58)
  have b173 : ¬ v 173 := u2x0 h.g7.c1083 b81
  exact u5x5 h.g7.c1066 (neg2 b170) b171 b172 b173 b174

theorem d2358 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 23 ∨ ¬ v 78 ∨ ¬ v 16 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b22 : v 22 := u3x2 h.g4.c471 (neg2 b61) (neg2 b78)
  exact u4x4 h.g2.c232 (neg2 b15) (neg2 b16) (neg2 b22) (neg2 b23)

theorem d2359 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 91 ∨ v 193 ∨ v 189 ∨ v 179 ∨ v 62 ∨ ¬ v 77 ∨ ¬ v 255 ∨ ¬ v 47 ∨ ¬ v 26 ∨ ¬ v 24 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b255 : v 255 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b45 : ¬ v 45 := u4x2 h.g3.c370 (neg2 b24) (neg2 b26) (neg2 b47)
  have b54 : ¬ v 54 := u3x1 h.g13.c1842 (neg2 b255) b45
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b44 : ¬ v 44 := u4x2 h.g3.c366 (neg2 b23) (neg2 b26) (neg2 b47)
  have b53 : ¬ v 53 := u3x1 h.g13.c1841 (neg2 b255) b44
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b61 : ¬ v 61 := u5x0 (d2358 v h) (neg2 b23) (neg2 b78) (neg2 b16) (neg2 b77)
  have b60 : v 60 := u4x1 h.g3.c451 b59 b61 b62
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b2 : v 2 := u3x2 h.g8.c1130 (neg2 b178) (neg2 b110)
  have b5 : v 5 := u3x2 h.g8.c1131 (neg2 b178) (neg2 b115)
  exact u4x4 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b23) (neg2 b24)

theorem d2360 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 110 ∨ ¬ v 115 ∨ ¬ v 24 ∨ ¬ v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g8.c1131 (neg2 b178) (neg2 b115)
  have b2 : v 2 := u3x2 h.g8.c1130 (neg2 b178) (neg2 b110)
  exact u4x4 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b23) (neg2 b24)

theorem d2361 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 110 ∨ ¬ v 115 ∨ v 142 ∨ v 118 ∨ v 113 ∨ ¬ v 24 ∨ ¬ v 51 ∨ ¬ v 95 ∨ ¬ v 23 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b141 : ¬ v 141 := u1x0 h.g6.c881 
  have b116 : ¬ v 116 := u1x0 h.g5.c715 
  have b111 : ¬ v 111 := u1x0 h.g5.c684 
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b178 : ¬ v 178 := u5x0 (d2360 v h) (neg2 b110) (neg2 b115) (neg2 b24) (neg2 b23)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b45 : ¬ v 45 := u4x2 h.g3.c370 (neg2 b24) (neg2 b26) (neg2 b47)
  have b44 : ¬ v 44 := u4x2 h.g3.c366 (neg2 b23) (neg2 b26) (neg2 b47)
  have b81 : ¬ v 81 := u3x1 h.g4.c554 (neg2 b95) b45
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b144 : v 144 := u5x4 h.g6.c879 (neg2 b140) b141 b142 b143
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b119 : ¬ v 119 := u3x0 h.g5.c743 (neg2 b88) b45
  have b114 : ¬ v 114 := u3x0 h.g5.c712 (neg2 b88) b44
  have b117 : v 117 := u5x2 h.g5.c713 (neg2 b115) b116 b118 b119
  have b112 : v 112 := u5x2 h.g5.c682 (neg2 b110) b111 b113 b114
  have b5 : v 5 := u3x2 h.g5.c724 (neg2 b117) (neg2 b51)
  have b2 : v 2 := u3x2 h.g5.c693 (neg2 b112) (neg2 b51)
  exact u4x4 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b23) (neg2 b24)

theorem d2362 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 255 ∨ v 187 ∨ ¬ v 24 ∨ ¬ v 51 ∨ ¬ v 95 ∨ ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 104 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b192 : v 192 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b255 : v 255 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b161 : ¬ v 161 := u1x0 h.g7.c1005 
  have b74 : ¬ v 74 := u2x1 h.g12.c1839 (neg2 b255)
  have b162 : ¬ v 162 := u2x0 h.g7.c1012 b74
  have b142 : ¬ v 142 := u2x0 h.g6.c888 b74
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b4 : ¬ v 4 := u4x0 h.g1.c154 (neg2 b6) (neg2 b23) (neg2 b24)
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b19 : ¬ v 19 := u4x1 h.g2.c240 (neg2 b16) (neg2 b23) (neg2 b26)
  have b163 : ¬ v 163 := u3x0 h.g7.c1023 (neg2 b77) b19
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b125 : ¬ v 125 := u3x1 h.g8.c1223 (neg2 b192) b19
  have b189 : ¬ v 189 := u4x2 h.g13.c2001 (neg2 b91) (neg2 b95) (neg2 b192)
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b47 : ¬ v 47 := u11x0 (d2361 v h) (neg2 b110) (neg2 b115) b142 b118 b113 (neg2 b24) (neg2 b51) (neg2 b95) (neg2 b23) (neg2 b26)
  have b88 : ¬ v 88 := u3x1 h.g4.c641 (neg2 b104) b47
  have b56 : ¬ v 56 := u3x1 h.g13.c1844 (neg2 b255) b47
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b160 : ¬ v 160 := u5x0 h.g7.c1003 b161 b162 b163 b164
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  exact u2x2 h.g9.c1316 (neg2 b201) b160

theorem d2363 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ v 187 ∨ v 186 ∨ ¬ v 95 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b191 : v 191 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b189 : ¬ v 189 := u4x2 h.g13.c2000 (neg2 b91) (neg2 b95) (neg2 b191)
  have b188 : ¬ v 188 := u4x2 h.g13.c1999 (neg2 b91) (neg2 b95) (neg2 b191)
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d2365 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 23 ∨ ¬ v 193 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 95 ∨ ¬ v 188 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b188 : v 188 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b213 : ¬ v 213 := u3x0 h.g10.c1438 (neg2 b150) b17
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b4 : ¬ v 4 := u4x0 h.g1.c154 (neg2 b6) (neg2 b23) (neg2 b24)
  have b208 : ¬ v 208 := u3x0 h.g10.c1393 (neg2 b110) b4
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b19 : ¬ v 19 := u4x1 h.g2.c240 (neg2 b16) (neg2 b23) (neg2 b26)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b160 : ¬ v 160 := u3x1 h.g9.c1230 (neg2 b193) b19
  have b125 : ¬ v 125 := u3x1 h.g8.c1178 (neg2 b188) b10
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b207 : ¬ v 207 := u3x0 h.g10.c1389 (neg2 b56) b10
  have b211 : ¬ v 211 := u3x0 h.g10.c1426 (neg2 b56) b19
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b130 : v 130 := u2x1 h.g10.c1428 (neg2 b212)
  have b20 : v 20 := u3x2 h.g9.c1231 (neg2 b193) (neg2 b165)
  have b27 : ¬ v 27 := u4x3 h.g2.c241 (neg2 b16) (neg2 b20) (neg2 b23)
  have b245 : ¬ v 245 := u3x0 h.g12.c1747 (neg2 b165) b27
  have b197 : ¬ v 197 := u3x0 h.g9.c1276 (neg2 b165) b27
  have b196 : ¬ v 196 := u3x0 h.g9.c1269 (neg2 b130) b27
  have b244 : ¬ v 244 := u3x0 h.g12.c1740 (neg2 b130) b27
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b99 : ¬ v 99 := u4x1 h.g13.c2029 (neg2 b91) (neg2 b188) (neg2 b195)
  have b32 : v 32 := u3x2 h.g9.c1306 (neg2 b199) (neg2 b55)
  have b100 : v 100 := u4x3 h.g4.c571 b97 b98 b99
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b58 : v 58 := u2x1 h.g12.c1726 (neg2 b243)
  have b25 : v 25 := u3x2 h.g12.c1731 (neg2 b243) (neg2 b55)
  have b35 : v 35 := u3x2 h.g9.c1308 (neg2 b199) (neg2 b58)
  have b28 : v 28 := u3x2 h.g9.c1263 (neg2 b195) (neg2 b58)
  exact u4x4 h.g3.c333 (neg2 b25) (neg2 b28) (neg2 b32) (neg2 b35)

theorem d2366 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 217 ∨ v 158 ∨ ¬ v 197 ∨ ¬ v 8 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 26 ∨ v 153 ∨ v 208 ∨ ¬ v 24 ∨ ¬ v 150 ∨ ¬ v 6 ∨ ¬ v 76 ∨ ¬ v 51 ∨ ¬ v 188 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b188 : v 188 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b151 : ¬ v 151 := u1x0 h.g6.c943 
  have b156 : ¬ v 156 := u1x0 h.g7.c974 
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b214 : ¬ v 214 := u2x0 h.g10.c1444 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b215 : ¬ v 215 := u3x0 h.g10.c1463 (neg2 b56) b26
  have b216 : v 216 := u5x3 h.g10.c1442 (neg2 b78) b214 b215 b217
  have b130 : v 130 := u2x1 h.g10.c1465 (neg2 b216)
  have b12 : v 12 := u3x2 h.g8.c1179 (neg2 b188) (neg2 b130)
  have b27 : ¬ v 27 := u4x3 h.g1.c161 (neg2 b6) (neg2 b12) (neg2 b24)
  have b165 : ¬ v 165 := u3x1 h.g9.c1276 (neg2 b197) b27
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b34 : v 34 := u3x2 h.g9.c1307 (neg2 b199) (neg2 b57)
  have b31 : ¬ v 31 := u4x2 h.g1.c182 (neg2 b6) (neg2 b12) (neg2 b34)
  have b32 : ¬ v 32 := u4x2 h.g1.c185 (neg2 b8) (neg2 b12) (neg2 b34)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b159 : ¬ v 159 := u3x0 h.g7.c1001 (neg2 b86) b32
  have b152 : v 152 := u5x2 h.g6.c941 (neg2 b150) b151 b153 b154
  have b157 : v 157 := u5x2 h.g7.c972 (neg2 b155) b156 b158 b159
  have b5 : v 5 := u3x2 h.g6.c952 (neg2 b152) (neg2 b51)
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d2367 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 23 ∨ ¬ v 193 ∨ ¬ v 91 ∨ ¬ v 51 ∨ ¬ v 95 ∨ ¬ v 188 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b188 : v 188 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b101 : ¬ v 101 := u1x0 h.g4.c613 
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b151 : ¬ v 151 := u1x0 h.g6.c943 
  have b156 : ¬ v 156 := u1x0 h.g7.c974 
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b4 : ¬ v 4 := u4x0 h.g1.c154 (neg2 b6) (neg2 b23) (neg2 b24)
  have b17 : ¬ v 17 := u4x1 h.g2.c238 (neg2 b16) (neg2 b23) (neg2 b24)
  have b208 : ¬ v 208 := u3x0 h.g10.c1393 (neg2 b110) b4
  have b153 : ¬ v 153 := u3x0 h.g6.c961 (neg2 b77) b17
  have b26 : ¬ v 26 := u8x0 (d2365 v h) (neg2 b24) (neg2 b23) (neg2 b193) (neg2 b91) (neg2 b51) (neg2 b95) (neg2 b188)
  have b103 : ¬ v 103 := u3x0 (d2209 v h) b26 b98
  have b104 : v 104 := u4x3 h.g4.c611 b101 b102 b103
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b85 : ¬ v 85 := u3x1 h.g4.c639 (neg2 b104) b26
  have b100 : ¬ v 100 := u2x0 h.g4.c595 b85
  have b99 : v 99 := u4x2 h.g4.c571 b97 b98 b100
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b195 : ¬ v 195 := u4x3 h.g13.c2029 (neg2 b91) (neg2 b99) (neg2 b188)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b196 : ¬ v 196 := u4x3 h.g13.c2091 (neg2 b95) (neg2 b99) (neg2 b193)
  have b25 : ¬ v 25 := u4x3 h.g2.c239 (neg2 b16) (neg2 b18) (neg2 b23)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b158 : ¬ v 158 := u3x0 h.g7.c993 (neg2 b78) b25
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b160 : ¬ v 160 := u3x1 h.g9.c1275 (neg2 b197) b26
  have b217 : ¬ v 217 := u3x0 h.g11.c1476 (neg2 b155) b25
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b199 : ¬ v 199 := u16x0 (d2366 v h) b217 b158 (neg2 b197) (neg2 b8) (neg2 b78) (neg2 b86) b26 b153 b208 (neg2 b24) (neg2 b150) (neg2 b6) (neg2 b76) (neg2 b51) (neg2 b188)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b30 : v 30 := u3x2 h.g9.c1311 (neg2 b200) (neg2 b110)
  have b31 : ¬ v 31 := u4x3 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30)
  have b32 : ¬ v 32 := u4x3 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b30)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b159 : ¬ v 159 := u3x0 h.g7.c1001 (neg2 b86) b32
  have b152 : v 152 := u5x2 h.g6.c941 (neg2 b150) b151 b153 b154
  have b157 : v 157 := u5x2 h.g7.c972 (neg2 b155) b156 b158 b159
  have b5 : v 5 := u3x2 h.g6.c952 (neg2 b152) (neg2 b51)
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d2369 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 91 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b81 : v 81 := u2x1 h.g6.c958 (neg2 b153)
  have b17 : v 17 := u3x2 h.g6.c961 (neg2 b153) (neg2 b77)
  have b45 : v 45 := u3x2 h.g4.c554 (neg2 b95) (neg2 b81)
  have b44 : v 44 := u3x2 h.g4.c514 (neg2 b91) (neg2 b81)
  exact u4x4 h.g2.c301 (neg2 b16) (neg2 b17) (neg2 b44) (neg2 b45)

theorem d2370 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 154 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b78 : ¬ v 78 := u3x1 h.g4.c551 (neg2 b95) b24
  have b85 : ¬ v 85 := u3x1 h.g7.c969 (neg2 b154) b24
  have b99 : ¬ v 99 := u2x0 h.g4.c588 b78
  have b100 : ¬ v 100 := u2x0 h.g4.c595 b85
  exact u4x4 h.g4.c571 b97 b98 b99 b100

theorem d2373 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 159 ∨ ¬ v 104 ∨ ¬ v 100 ∨ ¬ v 193 ∨ ¬ v 51 ∨ ¬ v 6 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b161 : ¬ v 161 := u1x0 h.g7.c1005 
  have b156 : ¬ v 156 := u1x0 h.g7.c974 
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b24 : v 24 := u3x2 h.g9.c1274 (neg2 b197) (neg2 b150)
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  have b199 : ¬ v 199 := u4x3 h.g14.c2159 (neg2 b100) (neg2 b104) (neg2 b197)
  have b18 : v 18 := u3x2 h.g9.c1229 (neg2 b193) (neg2 b155)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b163 : ¬ v 163 := u3x0 h.g7.c1022 (neg2 b76) b10
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b31 : v 31 := u3x2 h.g9.c1319 (neg2 b201) (neg2 b150)
  have b19 : v 19 := u3x2 h.g9.c1230 (neg2 b193) (neg2 b160)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b8 : ¬ v 8 := u4x1 h.g1.c180 (neg2 b6) (neg2 b31) (neg2 b32)
  have b164 : ¬ v 164 := u3x0 h.g7.c1032 (neg2 b86) b33
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b162 : v 162 := u5x2 h.g7.c1003 (neg2 b160) b161 b163 b164
  have b157 : v 157 := u5x2 h.g7.c972 (neg2 b155) b156 b158 b159
  have b9 : v 9 := u3x2 h.g7.c1014 (neg2 b162) (neg2 b51)
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  exact u4x4 h.g0.c37 (neg2 b7) (neg2 b9) (neg2 b18) (neg2 b19)

theorem d2375 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 104 ∨ ¬ v 100 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  exact u4x4 h.g2.c310 (neg2 b18) (neg2 b19) (neg2 b46) (neg2 b47)

theorem d2379 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 85 ∨ v 163 ∨ v 162 ∨ ¬ v 26 ∨ ¬ v 193 ∨ v 198 ∨ ¬ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b161 : ¬ v 161 := u1x0 h.g7.c1005 
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b200 : ¬ v 200 := u4x3 h.g13.c2130 (neg2 b96) (neg2 b104) (neg2 b193)
  have b199 : ¬ v 199 := u4x3 h.g13.c2129 (neg2 b96) (neg2 b104) (neg2 b193)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b164 : ¬ v 164 := u3x0 h.g7.c1032 (neg2 b86) b33
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  exact u5x5 h.g7.c1003 (neg2 b160) b161 b162 b163 b164

theorem d2380 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ ¬ v 100 ∨ ¬ v 47 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b164 : v 164 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b88 : v 88 := u2x1 h.g7.c1027 (neg2 b164)
  have b33 : v 33 := u3x2 h.g7.c1032 (neg2 b164) (neg2 b86)
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  exact u4x4 h.g3.c415 (neg2 b32) (neg2 b33) (neg2 b46) (neg2 b47)

theorem d2384 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 2 ∨ ¬ v 147 ∨ ¬ v 5 ∨ ¬ v 152 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b147 : v 147 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b152 : v 152 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : v 38 := u3x2 h.g6.c957 (neg2 b152) (neg2 b73)
  have b37 : v 37 := u3x2 h.g6.c926 (neg2 b147) (neg2 b73)
  exact u4x4 h.g0.c91 (neg2 b2) (neg2 b5) (neg2 b37) (neg2 b38)

theorem d2385 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 247 ∨ v 201 ∨ v 128 ∨ ¬ v 86 ∨ v 127 ∨ v 198 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b126 : ¬ v 126 := u1x0 h.g5.c777 
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b56 : ¬ v 56 := u3x1 h.g12.c1769 (neg2 b247) b33
  have b125 : ¬ v 125 := u5x0 h.g5.c775 b126 b127 b128 b129
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d2388 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 85 ∨ ¬ v 38 ∨ ¬ v 26 ∨ ¬ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b119 : v 119 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : v 87 := u2x1 h.g5.c737 (neg2 b119)
  have b24 : v 24 := u3x2 h.g5.c741 (neg2 b119) (neg2 b85)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  exact u4x4 h.g3.c349 (neg2 b24) (neg2 b26) (neg2 b38) (neg2 b40)

theorem d2389 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ ¬ v 77 ∨ v 201 ∨ v 19 ∨ v 213 ∨ v 128 ∨ v 73 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b126 : ¬ v 126 := u1x0 h.g5.c777 
  have b133 : ¬ v 133 := u1x0 h.g6.c824 
  have b131 : ¬ v 131 := u1x0 h.g6.c808 
  have b132 : ¬ v 132 := u2x0 h.g6.c815 b73
  have b127 : ¬ v 127 := u2x0 h.g5.c784 b73
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b129 : ¬ v 129 := u2x0 h.g6.c799 b87
  have b134 : ¬ v 134 := u2x0 h.g6.c831 b87
  have b125 : ¬ v 125 := u5x0 h.g5.c775 b126 b127 b128 b129
  have b130 : ¬ v 130 := u5x0 h.g6.c806 b131 b132 b133 b134
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b212 : ¬ v 212 := u2x0 h.g10.c1428 b130
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  exact u3x3 h.g10.c1426 (neg2 b211) (neg2 b56) b19

theorem d2393 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 189 ∨ v 244 ∨ v 196 ∨ v 113 ∨ v 112 ∨ ¬ v 51 ∨ v 25 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b111 : ¬ v 111 := u1x0 h.g5.c684 
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b114 : ¬ v 114 := u3x0 h.g5.c710 (neg2 b85) b23
  have b110 : ¬ v 110 := u5x0 h.g5.c682 b111 b112 b113 b114
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b195 : ¬ v 195 := u3x0 h.g9.c1259 (neg2 b53) b23
  have b243 : ¬ v 243 := u3x0 h.g12.c1729 (neg2 b53) b23
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  exact u3x3 h.g12.c1745 (neg2 b245) (neg2 b155) b25

theorem d2394 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 191 ∨ v 244 ∨ v 196 ∨ v 118 ∨ v 117 ∨ ¬ v 51 ∨ v 25 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b116 : ¬ v 116 := u1x0 h.g5.c715 
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b119 : ¬ v 119 := u3x0 h.g5.c741 (neg2 b85) b24
  have b115 : ¬ v 115 := u5x0 h.g5.c713 b116 b117 b118 b119
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b245 : ¬ v 245 := u3x0 h.g12.c1744 (neg2 b150) b24
  have b197 : ¬ v 197 := u3x0 h.g9.c1274 (neg2 b150) b24
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : ¬ v 55 := u3x1 h.g12.c1731 (neg2 b243) b25
  exact u2x2 h.g9.c1256 (neg2 b195) b55

theorem d2395 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 113 ∨ v 112 ∨ v 196 ∨ v 244 ∨ v 25 ∨ ¬ v 51 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b189 : v 189 := u9x1 (d2393 v h) b23 b244 b196 b113 b112 (neg2 b51) b25 (neg2 b85)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b197 : ¬ v 197 := u3x0 h.g9.c1273 (neg2 b145) b23
  have b245 : ¬ v 245 := u3x0 h.g12.c1743 (neg2 b145) b23
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  exact u3x3 h.g12.c1731 (neg2 b243) (neg2 b55) b25

theorem d2396 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 73 ∨ v 196 ∨ v 244 ∨ ¬ v 5 ∨ v 25 ∨ ¬ v 2 ∨ ¬ v 51 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b117 : ¬ v 117 := u2x0 h.g5.c722 b73
  have b112 : ¬ v 112 := u2x0 h.g5.c691 b73
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b23 : v 23 := u8x0 (d2395 v h) b113 b112 b196 b244 b25 (neg2 b51) (neg2 b85)
  have b24 : ¬ v 24 := u4x3 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b23)
  have b191 : v 191 := u9x1 (d2394 v h) b24 b244 b196 b118 b117 (neg2 b51) b25 (neg2 b85)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b195 : ¬ v 195 := u3x0 h.g9.c1260 (neg2 b54) b24
  have b243 : ¬ v 243 := u3x0 h.g12.c1730 (neg2 b54) b24
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  exact u3x3 h.g12.c1745 (neg2 b245) (neg2 b155) b25

theorem d2397 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 100 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b101 : ¬ v 101 := u1x0 h.g4.c613 
  have b102 : ¬ v 102 := u2x1 h.g14.c2153 (neg2 b100)
  have b103 : ¬ v 103 := u2x1 h.g14.c2154 (neg2 b100)
  have b104 : v 104 := u4x3 h.g4.c611 b101 b102 b103
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  exact u4x4 h.g3.c436 (neg2 b39) (neg2 b40) (neg2 b46) (neg2 b47)

theorem d2408 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 145 ∨ ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 140 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : v 22 := u3x2 h.g9.c1272 (neg2 b197) (neg2 b140)
  have b23 : v 23 := u3x2 h.g9.c1273 (neg2 b197) (neg2 b145)
  exact u4x4 h.g3.c358 (neg2 b22) (neg2 b23) (neg2 b43) (neg2 b44)

theorem d2409 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 179 ∨ ¬ v 157 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b229 : ¬ v 229 := u1x0 h.g11.c1585 
  have b257 : ¬ v 257 := u1x0 h.g13.c1854 
  have b141 : ¬ v 141 := u1x0 h.g6.c881 
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b55 : ¬ v 55 := u2x1 h.g7.c982 (neg2 b157)
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b74 : v 74 := u2x1 h.g7.c981 (neg2 b157)
  have b255 : ¬ v 255 := u2x0 h.g12.c1839 (neg2 b74)
  have b227 : ¬ v 227 := u2x0 h.g11.c1570 (neg2 b74)
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b226 : ¬ v 226 := u2x0 h.g11.c1556 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b142 : ¬ v 142 := u3x0 (d2269 v h) (neg2 b90) (neg2 b60)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b44 : v 44 := u3x2 h.g4.c507 (neg2 b90) (neg2 b74)
  have b187 : ¬ v 187 := u4x3 h.g13.c1872 (neg2 b60) (neg2 b90) (neg2 b179)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b188 : ¬ v 188 := u4x3 h.g13.c1873 (neg2 b60) (neg2 b90) (neg2 b179)
  have b46 : ¬ v 46 := u4x3 h.g1.c113 (neg2 b2) (neg2 b7) (neg2 b44)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b197 : ¬ v 197 := u5x0 (d2408 v h) (neg2 b145) (neg2 b43) (neg2 b44) (neg2 b140)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b228 : ¬ v 228 := u3x0 h.g11.c1581 (neg2 b120) b46
  have b256 : ¬ v 256 := u3x0 h.g13.c1850 (neg2 b120) b46
  have b81 : ¬ v 81 := u5x0 h.g11.c1554 b226 b227 b228 b229
  have b88 : ¬ v 88 := u5x0 h.g12.c1823 b254 b255 b256 b257
  have b143 : ¬ v 143 := u2x0 h.g6.c896 b81
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  exact u5x5 h.g6.c879 (neg2 b140) b141 b142 b143 b144

theorem d2412 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 187 ∨ ¬ v 91 ∨ ¬ v 197 ∨ ¬ v 7 ∨ ¬ v 74 ∨ ¬ v 105 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b101 : ¬ v 101 := u1x0 h.g4.c613 
  have b161 : ¬ v 161 := u1x0 h.g7.c1005 
  have b229 : ¬ v 229 := u1x0 h.g11.c1585 
  have b133 : ¬ v 133 := u1x0 h.g6.c824 
  have b131 : ¬ v 131 := u1x0 h.g6.c808 
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b227 : ¬ v 227 := u2x0 h.g11.c1570 (neg2 b74)
  have b226 : ¬ v 226 := u2x0 h.g11.c1556 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b100 : v 100 := u4x3 h.g4.c571 b97 b98 b99
  have b104 : v 104 := u4x3 h.g4.c611 b101 b102 b103
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  have b199 : ¬ v 199 := u4x3 h.g14.c2159 (neg2 b100) (neg2 b104) (neg2 b197)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b9 : ¬ v 9 := u4x1 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b19)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b164 : ¬ v 164 := u3x0 h.g7.c1032 (neg2 b86) b33
  have b162 : ¬ v 162 := u3x0 h.g7.c1014 (neg2 b51) b9
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b163 : v 163 := u5x3 h.g7.c1003 (neg2 b160) b161 b162 b164
  have b81 : v 81 := u2x1 h.g7.c1020 (neg2 b163)
  have b10 : v 10 := u3x2 h.g7.c1022 (neg2 b163) (neg2 b76)
  have b228 : v 228 := u5x3 h.g11.c1554 (neg2 b81) b226 b227 b229
  have b8 : ¬ v 8 := u4x0 h.g1.c142 (neg2 b10) (neg2 b18) (neg2 b19)
  have b130 : v 130 := u2x1 h.g11.c1577 (neg2 b228)
  have b43 : v 43 := u3x2 h.g11.c1578 (neg2 b228) (neg2 b105)
  have b189 : ¬ v 189 := u3x0 h.g8.c1184 (neg2 b155) b8
  have b132 : v 132 := u5x2 h.g6.c806 (neg2 b130) b131 b133 b134
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b48 : v 48 := u3x2 h.g6.c822 (neg2 b132) (neg2 b74)
  have b12 : v 12 := u3x2 h.g8.c1179 (neg2 b188) (neg2 b130)
  have b3 : v 3 := u3x2 h.g8.c1175 (neg2 b188) (neg2 b105)
  exact u4x4 h.g2.c215 (neg2 b3) (neg2 b12) (neg2 b43) (neg2 b48)

theorem d2413 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 201 ∨ ¬ v 32 ∨ ¬ v 16 ∨ v 187 ∨ ¬ v 7 ∨ ¬ v 178 ∨ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b2 : ¬ v 2 := u4x0 h.g0.c29 (neg2 b7) (neg2 b16) (neg2 b18)
  have b145 : ¬ v 145 := u3x1 h.g9.c1318 (neg2 b201) b30
  have b110 : ¬ v 110 := u3x1 h.g8.c1130 (neg2 b178) b2
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d2414 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 104 ∨ ¬ v 95 ∨ v 187 ∨ ¬ v 91 ∨ ¬ v 197 ∨ ¬ v 7 ∨ ¬ v 74 ∨ ¬ v 178 ∨ v 198 ∨ v 190 ∨ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b116 : ¬ v 116 := u1x0 h.g5.c715 
  have b111 : ¬ v 111 := u1x0 h.g5.c684 
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b200 : ¬ v 200 := u4x3 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197)
  have b199 : ¬ v 199 := u4x3 h.g14.c2159 (neg2 b100) (neg2 b104) (neg2 b197)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b18 : ¬ v 18 := u8x0 (d2413 v h) (neg2 b201) (neg2 b32) (neg2 b16) b187 (neg2 b7) (neg2 b178) b186
  have b193 : ¬ v 193 := u3x0 h.g9.c1229 (neg2 b155) b18
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b189 : ¬ v 189 := u4x2 h.g13.c2001 (neg2 b91) (neg2 b95) (neg2 b192)
  have b15 : v 15 := u3x2 h.g8.c1220 (neg2 b192) (neg2 b105)
  have b5 : v 5 := u3x2 h.g8.c1131 (neg2 b178) (neg2 b115)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b3 : v 3 := u3x2 h.g8.c1175 (neg2 b188) (neg2 b105)
  have b119 : ¬ v 119 := u3x0 h.g5.c742 (neg2 b86) b31
  have b2 : v 2 := u3x2 h.g8.c1130 (neg2 b178) (neg2 b110)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b4 : ¬ v 4 := u4x1 h.g1.c127 (neg2 b3) (neg2 b15) (neg2 b16)
  have b30 : ¬ v 30 := u4x2 h.g0.c71 (neg2 b2) (neg2 b7) (neg2 b32)
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b117 : v 117 := u5x2 h.g5.c713 (neg2 b115) b116 b118 b119
  have b112 : v 112 := u5x2 h.g5.c682 (neg2 b110) b111 b113 b114
  have b45 : v 45 := u3x2 h.g5.c729 (neg2 b117) (neg2 b74)
  have b44 : v 44 := u3x2 h.g5.c698 (neg2 b112) (neg2 b74)
  exact u4x4 h.g1.c112 (neg2 b2) (neg2 b5) (neg2 b44) (neg2 b45)

theorem d2415 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ v 187 ∨ ¬ v 91 ∨ ¬ v 197 ∨ ¬ v 7 ∨ ¬ v 74 ∨ ¬ v 178 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b146 : ¬ v 146 := u1x0 h.g6.c912 
  have b151 : ¬ v 151 := u1x0 h.g6.c943 
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b96 : ¬ v 96 := u8x0 (d2412 v h) b187 (neg2 b91) (neg2 b197) (neg2 b7) (neg2 b74) (neg2 b105) (neg2 b51)
  have b95 : v 95 := u4x2 h.g4.c531 b93 b94 b96
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b100 : ¬ v 100 := u12x0 (d2414 v h) (neg2 b104) (neg2 b95) b187 (neg2 b91) (neg2 b197) (neg2 b7) (neg2 b74) (neg2 b178) b198 b190 b186
  have b99 : v 99 := u4x2 h.g4.c571 b97 b98 b100
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b2 : ¬ v 2 := u4x0 h.g0.c29 (neg2 b7) (neg2 b16) (neg2 b18)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b4 : ¬ v 4 := u4x0 h.g1.c134 (neg2 b8) (neg2 b16) (neg2 b18)
  have b110 : ¬ v 110 := u3x1 h.g8.c1130 (neg2 b178) b2
  have b147 : ¬ v 147 := u3x0 h.g6.c921 (neg2 b51) b2
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b115 : ¬ v 115 := u3x1 h.g8.c1131 (neg2 b178) b5
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b149 : v 149 := u5x4 h.g6.c910 (neg2 b145) b146 b147 b148
  have b154 : v 154 := u5x4 h.g6.c941 (neg2 b150) b151 b152 b153
  have b30 : v 30 := u3x2 h.g6.c939 (neg2 b149) (neg2 b86)
  have b31 : v 31 := u3x2 h.g7.c970 (neg2 b154) (neg2 b86)
  exact u4x4 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d2416 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 91 ∨ ¬ v 197 ∨ ¬ v 7 ∨ ¬ v 74 ∨ ¬ v 178 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : ¬ v 187 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b101 : ¬ v 101 := u1x0 h.g4.c613 
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b96 : ¬ v 96 := u8x0 (d2412 v h) b187 (neg2 b91) (neg2 b197) (neg2 b7) (neg2 b74) (neg2 b105) (neg2 b51)
  have b95 : v 95 := u4x2 h.g4.c531 b93 b94 b96
  have b104 : ¬ v 104 := u8x0 (d2415 v h) b187 (neg2 b91) (neg2 b197) (neg2 b7) (neg2 b74) (neg2 b178) (neg2 b51)
  have b103 : v 103 := u4x2 h.g4.c611 b101 b102 b104
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b31 : ¬ v 31 := u4x1 (d2264 v h) (neg2 b91) (neg2 b103) (neg2 b79)
  exact u3x3 h.g4.c552 (neg2 b95) (neg2 b79) b31

theorem d2417 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b96 : ¬ v 96 := u2x0 h.g13.c2124 (neg2 b103)
  have b31 : ¬ v 31 := u4x1 (d2264 v h) (neg2 b91) (neg2 b103) (neg2 b79)
  have b95 : v 95 := u4x2 h.g4.c531 b93 b94 b96
  exact u3x3 h.g4.c552 (neg2 b95) (neg2 b79) b31

theorem d2418 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 199 ∨ v 247 ∨ ¬ v 86 ∨ ¬ v 155 ∨ ¬ v 178 ∨ v 246 ∨ v 198 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b201 : ¬ v 201 := u3x0 h.g9.c1320 (neg2 b155) b32
  have b249 : ¬ v 249 := u3x0 h.g12.c1782 (neg2 b155) b32
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b9 : v 9 := u3x2 h.g8.c1133 (neg2 b178) (neg2 b125)
  have b33 : v 33 := u3x2 h.g12.c1776 (neg2 b248) (neg2 b125)
  have b35 : v 35 := u3x2 h.g9.c1315 (neg2 b200) (neg2 b135)
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  exact u4x4 h.g0.c83 (neg2 b9) (neg2 b13) (neg2 b33) (neg2 b35)

theorem d2419 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 32 ∨ ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 77 ∨ ¬ v 104 ∨ ¬ v 60 ∨ ¬ v 76 ∨ ¬ v 157 ∨ ¬ v 178 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u1x0 h.g4.c653 
  have b126 : ¬ v 126 := u1x0 h.g5.c777 
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b74 : v 74 := u2x1 h.g7.c981 (neg2 b157)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b29 : v 29 := u3x2 h.g9.c1310 (neg2 b200) (neg2 b105)
  have b9 : v 9 := u3x2 h.g8.c1133 (neg2 b178) (neg2 b125)
  have b3 : ¬ v 3 := u4x0 h.g1.c171 (neg2 b8) (neg2 b29) (neg2 b32)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b7) (neg2 b29) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b7) (neg2 b9) (neg2 b32)
  have b19 : ¬ v 19 := u4x3 h.g0.c37 (neg2 b7) (neg2 b9) (neg2 b18)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b128 : ¬ v 128 := u3x0 h.g5.c795 (neg2 b77) b19
  have b109 : v 109 := u5x4 h.g4.c651 (neg2 b105) b106 b107 b108
  have b127 : v 127 := u5x2 h.g5.c775 (neg2 b125) b126 b128 b129
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b73 : v 73 := u2x1 h.g5.c784 (neg2 b127)
  have b47 : v 47 := u3x2 h.g5.c791 (neg2 b127) (neg2 b74)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  exact u4x4 h.g3.c424 (neg2 b36) (neg2 b40) (neg2 b43) (neg2 b47)

theorem d2420 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 31 ∨ ¬ v 95 ∨ ¬ v 91 ∨ ¬ v 197 ∨ ¬ v 157 ∨ ¬ v 178 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b101 : ¬ v 101 := u1x0 h.g4.c613 
  have b151 : ¬ v 151 := u1x0 h.g6.c943 
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u4x3 h.g4.c611 b101 b102 b103
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b74 : v 74 := u2x1 h.g7.c981 (neg2 b157)
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b187 : v 187 := u7x0 (d2416 v h) (neg2 b91) (neg2 b197) (neg2 b7) (neg2 b74) (neg2 b178) (neg2 b51)
  have b61 : ¬ v 61 := u4x0 h.g13.c1879 (neg2 b91) (neg2 b178) (neg2 b187)
  have b60 : v 60 := u4x1 h.g3.c451 b59 b61 b62
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b18 : v 18 := u3x2 h.g4.c591 (neg2 b99) (neg2 b77)
  have b8 : v 8 := u3x2 h.g4.c590 (neg2 b99) (neg2 b76)
  have b24 : v 24 := u3x2 h.g4.c551 (neg2 b95) (neg2 b78)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b17 : ¬ v 17 := u4x2 h.g1.c138 (neg2 b6) (neg2 b8) (neg2 b18)
  have b4 : ¬ v 4 := u4x0 h.g1.c134 (neg2 b8) (neg2 b16) (neg2 b18)
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b115 : ¬ v 115 := u3x1 h.g8.c1131 (neg2 b178) b5
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b150 : ¬ v 150 := u5x0 h.g6.c941 b151 b152 b153 b154
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b247 : ¬ v 247 := u3x0 h.g12.c1767 (neg2 b54) b31
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b32 : v 32 := u8x0 (d2418 v h) b199 b247 (neg2 b86) (neg2 b155) (neg2 b178) b246 b198
  have b200 : ¬ v 200 := u11x0 (d2419 v h) (neg2 b32) (neg2 b8) (neg2 b18) (neg2 b77) (neg2 b104) (neg2 b60) (neg2 b76) (neg2 b157) (neg2 b178) (neg2 b51)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b26 : v 26 := u3x2 h.g9.c1275 (neg2 b197) (neg2 b160)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g2.c240 (neg2 b16) (neg2 b23) (neg2 b26)
  have b209 : ¬ v 209 := u3x0 h.g10.c1403 (neg2 b160) b10
  have b213 : ¬ v 213 := u3x0 h.g10.c1440 (neg2 b160) b19
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b3 : v 3 := u3x2 h.g10.c1392 (neg2 b208) (neg2 b105)
  have b15 : v 15 := u3x2 h.g10.c1429 (neg2 b212) (neg2 b105)
  exact u4x4 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b15) (neg2 b18)

theorem d2421 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 77 ∨ ¬ v 32 ∨ ¬ v 18 ∨ ¬ v 105 ∨ ¬ v 51 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b106 : ¬ v 106 := u1x0 h.g4.c653 
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b15 : ¬ v 15 := u4x2 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b18)
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  exact u5x5 h.g4.c651 (neg2 b105) b106 b107 b108 b109

theorem d2423 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 108 ∨ ¬ v 7 ∨ ¬ v 32 ∨ ¬ v 18 ∨ ¬ v 105 ∨ ¬ v 51 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u1x0 h.g4.c653 
  have b1 : ¬ v 1 := u4x0 h.g0.c24 (neg2 b7) (neg2 b15) (neg2 b18)
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  exact u5x5 h.g4.c651 (neg2 b105) b106 b107 b108 b109

theorem d2425 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 16 ∨ ¬ v 201 ∨ ¬ v 157 ∨ ¬ v 32 ∨ ¬ v 18 ∨ ¬ v 51 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b161 : ¬ v 161 := u1x0 h.g7.c1005 
  have b229 : ¬ v 229 := u1x0 h.g11.c1585 
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b74 : v 74 := u2x1 h.g7.c981 (neg2 b157)
  have b227 : ¬ v 227 := u2x0 h.g11.c1570 (neg2 b74)
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b226 : ¬ v 226 := u2x0 h.g11.c1556 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b9 : ¬ v 9 := u4x1 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b19)
  have b164 : ¬ v 164 := u3x0 h.g7.c1032 (neg2 b86) b33
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b162 : ¬ v 162 := u3x0 h.g7.c1014 (neg2 b51) b9
  have b179 : ¬ v 179 := u3x0 h.g8.c1140 (neg2 b160) b9
  have b163 : v 163 := u5x3 h.g7.c1003 (neg2 b160) b161 b162 b164
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b81 : v 81 := u2x1 h.g7.c1020 (neg2 b163)
  have b187 : v 187 := u8x4 (d2413 v h) (neg2 b18) (neg2 b201) (neg2 b32) (neg2 b16) (neg2 b7) (neg2 b178) b186
  have b228 : v 228 := u5x3 h.g11.c1554 (neg2 b81) b226 b227 b229
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b130 : v 130 := u2x1 h.g11.c1577 (neg2 b228)
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b11 : v 11 := u3x2 h.g8.c1134 (neg2 b178) (neg2 b130)
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b7) (neg2 b11) (neg2 b32)
  exact u3x3 h.g12.c1777 (neg2 b248) (neg2 b130) b34

theorem d2426 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 178 ∨ ¬ v 191 ∨ ¬ v 201 ∨ ¬ v 77 ∨ ¬ v 7 ∨ ¬ v 32 ∨ ¬ v 18 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b191 : v 191 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b106 : ¬ v 106 := u1x0 h.g4.c653 
  have b252 : ¬ v 252 := u1x0 h.g12.c1809 
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b250 : ¬ v 250 := u2x0 h.g12.c1787 (neg2 b51)
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b29 : v 29 := u3x2 h.g12.c1772 (neg2 b248) (neg2 b105)
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b7) (neg2 b29) (neg2 b32)
  have b21 : ¬ v 21 := u4x3 h.g0.c39 (neg2 b7) (neg2 b13) (neg2 b18)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b7) (neg2 b13) (neg2 b32)
  have b108 : ¬ v 108 := u3x0 h.g5.c671 (neg2 b77) b15
  have b107 : ¬ v 107 := u3x0 h.g5.c662 (neg2 b51) b1
  have b58 : ¬ v 58 := u3x1 h.g8.c1218 (neg2 b191) b21
  have b170 : ¬ v 170 := u3x1 h.g9.c1322 (neg2 b201) b35
  have b109 : v 109 := u5x4 h.g4.c651 (neg2 b105) b106 b107 b108
  have b251 : ¬ v 251 := u2x0 h.g12.c1800 b58
  have b253 : ¬ v 253 := u2x0 h.g12.c1816 b170
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  exact u5x5 h.g12.c1785 (neg2 b87) b250 b251 b252 b253

theorem d2427 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 201 ∨ ¬ v 77 ∨ ¬ v 7 ∨ ¬ v 32 ∨ ¬ v 18 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b174 : ¬ v 174 := u1x0 h.g7.c1091 
  have b171 : ¬ v 171 := u1x0 h.g7.c1068 
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b21 : ¬ v 21 := u4x1 h.g2.c270 (neg2 b18) (neg2 b32) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g0.c81 (neg2 b7) (neg2 b32) (neg2 b35)
  have b173 : ¬ v 173 := u3x0 h.g7.c1086 (neg2 b77) b21
  have b172 : ¬ v 172 := u3x0 h.g7.c1077 (neg2 b51) b13
  exact u5x5 h.g7.c1066 (neg2 b170) b171 b172 b173 b174

theorem d2428 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 201 ∨ ¬ v 95 ∨ v 192 ∨ ¬ v 157 ∨ ¬ v 32 ∨ ¬ v 18 ∨ ¬ v 51 ∨ ¬ v 104 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : v 201 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b141 : ¬ v 141 := u1x0 h.g6.c881 
  have b257 : ¬ v 257 := u1x0 h.g13.c1854 
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b170 : ¬ v 170 := u7x0 (d2427 v h) (neg2 b201) (neg2 b77) (neg2 b7) (neg2 b32) (neg2 b18) (neg2 b51)
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b55 : ¬ v 55 := u2x1 h.g7.c982 (neg2 b157)
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b74 : v 74 := u2x1 h.g7.c981 (neg2 b157)
  have b255 : ¬ v 255 := u2x0 h.g12.c1839 (neg2 b74)
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b2 : ¬ v 2 := u4x0 h.g0.c29 (neg2 b7) (neg2 b16) (neg2 b18)
  have b75 : ¬ v 75 := u3x1 h.g4.c509 (neg2 b91) b2
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b60 : v 60 := u4x1 h.g3.c451 b59 b61 b62
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b19 : ¬ v 19 := u8x0 (d2425 v h) (neg2 b16) (neg2 b201) (neg2 b157) (neg2 b32) (neg2 b18) (neg2 b51) (neg2 b86)
  have b193 : ¬ v 193 := u3x0 h.g9.c1230 (neg2 b160) b19
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b187 : v 187 := u5x1 (d2363 v h) (neg2 b191) b186 (neg2 b95) (neg2 b91)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b178 : ¬ v 178 := u9x1 (d2426 v h) (neg2 b248) (neg2 b191) (neg2 b201) (neg2 b77) (neg2 b7) (neg2 b32) (neg2 b18) (neg2 b51)
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b29 : v 29 := u3x2 h.g9.c1317 (neg2 b201) (neg2 b140)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b43)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b1 : ¬ v 1 := u4x0 h.g0.c66 (neg2 b7) (neg2 b29) (neg2 b32)
  have b143 : ¬ v 143 := u3x0 h.g6.c899 (neg2 b77) b15
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b144 : v 144 := u5x4 h.g6.c879 (neg2 b140) b141 b142 b143
  have b88 : v 88 := u2x1 h.g6.c903 (neg2 b144)
  have b256 : v 256 := u5x3 h.g12.c1823 (neg2 b88) b254 b255 b257
  have b47 : v 47 := u3x2 h.g4.c641 (neg2 b104) (neg2 b88)
  have b120 : ¬ v 120 := u3x1 h.g13.c1850 (neg2 b256) b46
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b26 : v 26 := u3x2 h.g9.c1275 (neg2 b197) (neg2 b160)
  have b22 : v 22 := u3x2 h.g9.c1272 (neg2 b197) (neg2 b140)
  exact u4x4 h.g3.c361 (neg2 b22) (neg2 b26) (neg2 b43) (neg2 b47)

theorem d2429 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 77 ∨ ¬ v 157 ∨ ¬ v 32 ∨ ¬ v 18 ∨ ¬ v 51 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b60 : v 60 := u2x1 (d2286 v h) (neg2 b90)
  have b179 : ¬ v 179 := u4x1 (d2409 v h) (neg2 b90) (neg2 b157) (neg2 b51)
  have b8 : v 8 := u3x2 h.g7.c984 (neg2 b157) (neg2 b69)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : ¬ v 105 := u9x6 (d2421 v h) (neg2 b3) (neg2 b8) (neg2 b7) (neg2 b77) (neg2 b32) (neg2 b18) (neg2 b51) (neg2 b86)
  exact u2x2 h.g8.c1129 (neg2 b178) b105

theorem d2430 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 100 ∨ v 123 ∨ ¬ v 43 ∨ ¬ v 104 ∨ ¬ v 178 ∨ v 195 ∨ ¬ v 7 ∨ ¬ v 74 ∨ ¬ v 32 ∨ v 194 := by
  apply Classical.byContradiction
  intro rejected
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b121 : ¬ v 121 := u1x0 h.g5.c746 
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b197 : ¬ v 197 := u4x2 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b200)
  have b29 : v 29 := u3x2 h.g9.c1310 (neg2 b200) (neg2 b105)
  have b9 : v 9 := u3x2 h.g8.c1133 (neg2 b178) (neg2 b125)
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b43)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b7) (neg2 b9) (neg2 b26)
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b122 : ¬ v 122 := u3x0 h.g5.c760 (neg2 b74) b46
  have b124 : ¬ v 124 := u3x0 h.g5.c772 (neg2 b85) b25
  exact u5x5 h.g5.c744 (neg2 b120) b121 b122 b123 b124

theorem d2431 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 86 ∨ ¬ v 178 ∨ ¬ v 95 ∨ ¬ v 77 ∨ ¬ v 157 ∨ ¬ v 32 ∨ ¬ v 18 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u1x0 h.g4.c613 
  have b89 : ¬ v 89 := u1x0 h.g4.c493 
  have b92 : ¬ v 92 := u1x0 (d2218 v h) 
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b146 : ¬ v 146 := u1x0 h.g6.c912 
  have b74 : v 74 := u2x1 h.g7.c981 (neg2 b157)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b90 : ¬ v 90 := u7x0 (d2429 v h) (neg2 b77) (neg2 b157) (neg2 b32) (neg2 b18) (neg2 b51) (neg2 b86)
  have b91 : v 91 := u4x2 h.g4.c491 b89 b90 b92
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b2 : ¬ v 2 := u4x0 h.g0.c29 (neg2 b7) (neg2 b16) (neg2 b18)
  have b75 : ¬ v 75 := u3x1 h.g4.c509 (neg2 b91) b2
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b60 : v 60 := u4x1 h.g3.c451 b59 b61 b62
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b110 : ¬ v 110 := u3x1 h.g8.c1130 (neg2 b178) b2
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b147 : ¬ v 147 := u3x0 h.g6.c921 (neg2 b51) b2
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u4x3 h.g4.c611 b101 b102 b103
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b55 : ¬ v 55 := u2x1 h.g7.c982 (neg2 b157)
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b8 : ¬ v 8 := u9x1 (d2421 v h) (neg2 b3) (neg2 b7) (neg2 b77) (neg2 b32) (neg2 b18) (neg2 b105) (neg2 b51) (neg2 b86)
  have b45 : ¬ v 45 := u4x3 h.g1.c212 (neg2 b3) (neg2 b6) (neg2 b43)
  have b99 : ¬ v 99 := u3x0 h.g4.c590 (neg2 b76) b8
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b81 : ¬ v 81 := u3x1 h.g4.c554 (neg2 b95) b45
  have b100 : v 100 := u4x3 h.g4.c571 b97 b98 b99
  have b148 : ¬ v 148 := u2x0 h.g6.c927 b81
  have b145 : ¬ v 145 := u5x0 h.g6.c910 b146 b147 b148 b149
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b199 : ¬ v 199 := u3x0 h.g9.c1304 (neg2 b53) b30
  have b247 : ¬ v 247 := u3x0 h.g12.c1766 (neg2 b53) b30
  have b200 : ¬ v 200 := u11x0 (d2430 v h) (neg2 b100) b123 (neg2 b43) (neg2 b104) (neg2 b178) b195 (neg2 b7) (neg2 b74) (neg2 b32) b194
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b170 : ¬ v 170 := u7x0 (d2427 v h) (neg2 b201) (neg2 b77) (neg2 b7) (neg2 b32) (neg2 b18) (neg2 b51)
  have b192 : v 192 := u9x3 (d2428 v h) (neg2 b91) (neg2 b201) (neg2 b95) (neg2 b157) (neg2 b32) (neg2 b18) (neg2 b51) (neg2 b104)
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b15 : v 15 := u3x2 h.g8.c1220 (neg2 b192) (neg2 b105)
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  exact u3x3 h.g12.c1772 (neg2 b248) (neg2 b105) b29

theorem d2432 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 201 ∨ ¬ v 43 ∨ ¬ v 104 ∨ ¬ v 76 ∨ ¬ v 178 ∨ v 98 ∨ ¬ v 157 ∨ ¬ v 32 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b55 : ¬ v 55 := u2x1 h.g7.c982 (neg2 b157)
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b74 : v 74 := u2x1 h.g7.c981 (neg2 b157)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b99 : ¬ v 99 := u3x0 h.g4.c590 (neg2 b76) b8
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b100 : v 100 := u4x3 h.g4.c571 b97 b98 b99
  have b200 : ¬ v 200 := u11x0 (d2430 v h) (neg2 b100) b123 (neg2 b43) (neg2 b104) (neg2 b178) b195 (neg2 b7) (neg2 b74) (neg2 b32) b194
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b196 : ¬ v 196 := u4x2 h.g14.c2158 (neg2 b100) (neg2 b104) (neg2 b199)
  have b197 : ¬ v 197 := u4x2 h.g14.c2159 (neg2 b100) (neg2 b104) (neg2 b199)
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d2433 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 178 ∨ ¬ v 95 ∨ ¬ v 77 ∨ ¬ v 157 ∨ ¬ v 32 ∨ ¬ v 18 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b92 : ¬ v 92 := u1x0 (d2218 v h) 
  have b89 : ¬ v 89 := u1x0 h.g4.c493 
  have b101 : ¬ v 101 := u1x0 h.g4.c613 
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b151 : ¬ v 151 := u1x0 h.g6.c943 
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b62 : ¬ v 62 := u2x0 h.g13.c1914 (neg2 b95)
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b74 : v 74 := u2x1 h.g7.c981 (neg2 b157)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b90 : ¬ v 90 := u7x0 (d2429 v h) (neg2 b77) (neg2 b157) (neg2 b32) (neg2 b18) (neg2 b51) (neg2 b86)
  have b91 : v 91 := u4x2 h.g4.c491 b89 b90 b92
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b104 : v 104 := u4x3 h.g4.c611 b101 b102 b103
  have b2 : ¬ v 2 := u4x0 h.g0.c29 (neg2 b7) (neg2 b16) (neg2 b18)
  have b75 : ¬ v 75 := u3x1 h.g4.c509 (neg2 b91) b2
  have b61 : ¬ v 61 := u2x0 h.g3.c468 b75
  have b60 : v 60 := u4x1 h.g3.c451 b59 b61 b62
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b3 : ¬ v 3 := u9x0 (d2431 v h) (neg2 b86) (neg2 b178) (neg2 b95) (neg2 b77) (neg2 b157) (neg2 b32) (neg2 b18) (neg2 b51)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b15 : ¬ v 15 := u8x0 (d2423 v h) b108 (neg2 b7) (neg2 b32) (neg2 b18) (neg2 b105) (neg2 b51) (neg2 b86)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b201 : ¬ v 201 := u9x1 (d2428 v h) (neg2 b91) (neg2 b95) b192 (neg2 b157) (neg2 b32) (neg2 b18) (neg2 b51) (neg2 b104)
  have b8 : v 8 := u10x0 (d2432 v h) b201 (neg2 b43) (neg2 b104) (neg2 b76) (neg2 b178) b98 (neg2 b157) (neg2 b32) (neg2 b51)
  have b200 : ¬ v 200 := u11x0 (d2419 v h) (neg2 b32) (neg2 b8) (neg2 b18) (neg2 b77) (neg2 b104) (neg2 b60) (neg2 b76) (neg2 b157) (neg2 b178) (neg2 b51)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b31 : ¬ v 31 := u4x2 h.g1.c180 (neg2 b6) (neg2 b8) (neg2 b32)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b152 : ¬ v 152 := u3x0 h.g6.c952 (neg2 b51) b5
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b54 : ¬ v 54 := u3x1 h.g9.c1305 (neg2 b199) b31
  have b150 : ¬ v 150 := u5x0 h.g6.c941 b151 b152 b153 b154
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d2434 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 95 ∨ ¬ v 77 ∨ ¬ v 157 ∨ ¬ v 32 ∨ ¬ v 18 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b101 : ¬ v 101 := u1x0 h.g4.c613 
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  have b92 : ¬ v 92 := u1x0 (d2218 v h) 
  have b89 : ¬ v 89 := u1x0 h.g4.c493 
  have b257 : ¬ v 257 := u1x0 h.g13.c1854 
  have b161 : ¬ v 161 := u1x0 h.g7.c1005 
  have b102 : ¬ v 102 := u2x1 h.g13.c2115 (neg2 b95)
  have b98 : ¬ v 98 := u2x1 h.g13.c2085 (neg2 b95)
  have b55 : ¬ v 55 := u2x1 h.g7.c982 (neg2 b157)
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b74 : v 74 := u2x1 h.g7.c981 (neg2 b157)
  have b255 : ¬ v 255 := u2x0 h.g12.c1839 (neg2 b74)
  have b7 : v 7 := u3x2 h.g7.c983 (neg2 b157) (neg2 b51)
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b86 : ¬ v 86 := u8x0 (d2433 v h) (neg2 b178) (neg2 b95) (neg2 b77) (neg2 b157) (neg2 b32) (neg2 b18) (neg2 b51)
  have b104 : ¬ v 104 := u2x0 h.g4.c635 b86
  have b103 : v 103 := u4x2 h.g4.c611 b101 b102 b104
  have b79 : v 79 := u2x1 h.g4.c628 (neg2 b103)
  have b100 : ¬ v 100 := u2x0 h.g14.c2154 (neg2 b103)
  have b91 : ¬ v 91 := u2x1 (d2417 v h) (neg2 b103)
  have b19 : v 19 := u3x2 h.g4.c631 (neg2 b103) (neg2 b77)
  have b99 : v 99 := u4x2 h.g4.c571 b97 b98 b100
  have b90 : v 90 := u4x1 h.g4.c491 b89 b91 b92
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b9 : ¬ v 9 := u4x1 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b19)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b163 : ¬ v 163 := u3x0 h.g7.c1025 (neg2 b79) b33
  have b162 : ¬ v 162 := u3x0 h.g7.c1014 (neg2 b51) b9
  have b125 : ¬ v 125 := u3x1 h.g8.c1133 (neg2 b178) b9
  have b256 : ¬ v 256 := u3x2 (d2299 v h) (neg2 b79) (neg2 b69)
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b88 : ¬ v 88 := u5x0 h.g12.c1823 b254 b255 b256 b257
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b160 : ¬ v 160 := u5x0 h.g7.c1003 b161 b162 b163 b164
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b197 : ¬ v 197 := u4x2 h.g14.c2150 (neg2 b99) (neg2 b103) (neg2 b199)
  have b196 : ¬ v 196 := u4x2 h.g14.c2149 (neg2 b99) (neg2 b103) (neg2 b199)
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d2435 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 18 ∨ ¬ v 199 ∨ ¬ v 91 ∨ ¬ v 6 ∨ ¬ v 179 ∨ ¬ v 7 ∨ ¬ v 32 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u1x0 h.g4.c613 
  have b111 : ¬ v 111 := u1x0 h.g5.c684 
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u4x3 h.g4.c611 b101 b102 b103
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b30 : ¬ v 30 := u4x2 h.g2.c260 (neg2 b16) (neg2 b18) (neg2 b32)
  have b2 : ¬ v 2 := u4x0 h.g0.c29 (neg2 b7) (neg2 b16) (neg2 b18)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b53 : ¬ v 53 := u3x1 h.g9.c1304 (neg2 b199) b30
  have b112 : ¬ v 112 := u3x0 h.g5.c693 (neg2 b51) b2
  have b145 : ¬ v 145 := u3x1 h.g8.c1137 (neg2 b179) b2
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b113 : v 113 := u5x3 h.g5.c682 (neg2 b110) b111 b112 b114
  have b80 : v 80 := u2x1 h.g5.c699 (neg2 b113)
  have b4 : v 4 := u3x2 h.g5.c701 (neg2 b113) (neg2 b76)
  have b38 : v 38 := u3x2 h.g4.c553 (neg2 b95) (neg2 b80)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  exact u4x4 h.g1.c196 (neg2 b4) (neg2 b6) (neg2 b37) (neg2 b38)

theorem d2436 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 199 ∨ ¬ v 104 ∨ v 195 ∨ v 194 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b196 : ¬ v 196 := u4x2 h.g14.c2158 (neg2 b100) (neg2 b104) (neg2 b199)
  have b197 : ¬ v 197 := u4x2 h.g14.c2159 (neg2 b100) (neg2 b104) (neg2 b199)
  exact u4x4 h.g9.c1241 b194 b195 b196 b197

theorem d2438 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 207 ∨ v 211 ∨ ¬ v 18 ∨ ¬ v 16 ∨ ¬ v 24 ∨ ¬ v 77 ∨ ¬ v 8 ∨ ¬ v 23 ∨ ¬ v 76 ∨ ¬ v 6 ∨ ¬ v 140 ∨ ¬ v 125 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b210 : ¬ v 210 := u2x0 h.g10.c1407 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b10 : ¬ v 10 := u4x1 h.g1.c160 (neg2 b6) (neg2 b24) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g2.c240 (neg2 b16) (neg2 b23) (neg2 b26)
  have b208 : ¬ v 208 := u3x0 h.g10.c1396 (neg2 b125) b10
  have b212 : ¬ v 212 := u3x0 h.g10.c1433 (neg2 b125) b19
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b3 : v 3 := u3x2 h.g10.c1399 (neg2 b209) (neg2 b140)
  have b15 : v 15 := u3x2 h.g10.c1436 (neg2 b213) (neg2 b140)
  exact u4x4 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b15) (neg2 b18)

theorem d2440 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 18 ∨ ¬ v 178 ∨ ¬ v 157 ∨ ¬ v 32 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  exact u7x7 (d2434 v h) (neg2 b178) (neg2 b95) (neg2 b77) (neg2 b157) (neg2 b32) (neg2 b18) (neg2 b51)

theorem d2441 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 29 ∨ ¬ v 178 ∨ ¬ v 157 ∨ ¬ v 32 ∨ ¬ v 99 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b62 : ¬ v 62 := u2x0 h.g13.c1944 (neg2 b99)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b95 : ¬ v 95 := u6x0 (d2440 v h) (neg2 b18) (neg2 b178) (neg2 b157) (neg2 b32) (neg2 b51)
  have b94 : v 94 := u4x1 h.g4.c531 b93 b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b61 : ¬ v 61 := u2x0 h.g13.c1905 (neg2 b94)
  have b60 : ¬ v 60 := u3x0 h.g3.c463 (neg2 b70) b15
  exact u4x4 h.g3.c451 b59 b60 b61 b62

theorem d2443 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 145 ∨ ¬ v 150 ∨ v 152 ∨ v 147 ∨ ¬ v 2 ∨ v 122 ∨ ¬ v 5 ∨ ¬ v 78 ∨ ¬ v 125 ∨ ¬ v 178 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b121 : ¬ v 121 := u1x0 h.g5.c746 
  have b151 : ¬ v 151 := u1x0 h.g6.c943 
  have b146 : ¬ v 146 := u1x0 h.g6.c912 
  have b9 : v 9 := u3x2 h.g8.c1133 (neg2 b178) (neg2 b125)
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b26 : v 26 := u3x2 h.g9.c1268 (neg2 b196) (neg2 b125)
  have b7 : v 7 := u3x2 h.g8.c1132 (neg2 b178) (neg2 b120)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b7) (neg2 b9) (neg2 b26)
  have b24 : ¬ v 24 := u4x2 h.g0.c55 (neg2 b5) (neg2 b9) (neg2 b26)
  have b23 : ¬ v 23 := u4x2 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b26)
  have b123 : ¬ v 123 := u3x0 h.g5.c765 (neg2 b78) b25
  have b153 : ¬ v 153 := u3x0 h.g6.c962 (neg2 b78) b24
  have b148 : ¬ v 148 := u3x0 h.g6.c931 (neg2 b78) b23
  have b124 : v 124 := u5x4 h.g5.c744 (neg2 b120) b121 b122 b123
  have b154 : v 154 := u5x4 h.g6.c941 (neg2 b150) b151 b152 b153
  have b149 : v 149 := u5x4 h.g6.c910 (neg2 b145) b146 b147 b148
  have b87 : v 87 := u2x1 h.g5.c768 (neg2 b124)
  have b38 : v 38 := u3x2 h.g7.c971 (neg2 b154) (neg2 b87)
  have b37 : v 37 := u3x2 h.g6.c940 (neg2 b149) (neg2 b87)
  exact u4x4 h.g0.c91 (neg2 b2) (neg2 b5) (neg2 b37) (neg2 b38)

theorem d2444 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ ¬ v 195 ∨ ¬ v 145 ∨ v 31 ∨ ¬ v 2 ∨ v 107 ∨ ¬ v 69 ∨ v 102 ∨ ¬ v 9 ∨ ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 105 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : ¬ v 101 := u1x0 h.g4.c613 
  have b257 : ¬ v 257 := u1x0 h.g13.c1854 
  have b106 : ¬ v 106 := u1x0 h.g4.c653 
  have b224 : ¬ v 224 := u1x0 h.g11.c1540 
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b88 : v 88 := u2x1 h.g7.c965 (neg2 b154)
  have b86 : ¬ v 86 := u3x1 h.g7.c970 (neg2 b154) b31
  have b104 : ¬ v 104 := u2x0 h.g4.c635 b86
  have b103 : v 103 := u4x2 h.g4.c611 b101 b102 b104
  have b135 : ¬ v 135 := u3x2 (d2263 v h) b104 (neg2 b69)
  have b256 : ¬ v 256 := u2x0 h.g13.c1846 b135
  have b255 : v 255 := u5x2 h.g12.c1823 (neg2 b88) b254 b256 b257
  have b58 : v 58 := u2x1 h.g12.c1838 (neg2 b255)
  have b46 : v 46 := u3x2 h.g13.c1843 (neg2 b255) (neg2 b55)
  have b28 : v 28 := u3x2 h.g9.c1263 (neg2 b195) (neg2 b58)
  have b43 : ¬ v 43 := u4x2 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b46)
  have b109 : ¬ v 109 := u3x0 h.g5.c681 (neg2 b88) b43
  have b108 : v 108 := u5x3 h.g4.c651 (neg2 b105) b106 b107 b109
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b40 : v 40 := u3x2 h.g4.c633 (neg2 b103) (neg2 b80)
  have b42 : ¬ v 42 := u6x1 (d2244 v h) (neg2 b103) (neg2 b28) (neg2 b51) (neg2 b69) (neg2 b80)
  have b37 : ¬ v 37 := u4x2 h.g0.c93 (neg2 b2) (neg2 b9) (neg2 b40)
  have b223 : ¬ v 223 := u3x0 h.g11.c1538 (neg2 b58) b42
  have b225 : ¬ v 225 := u3x0 h.g11.c1549 (neg2 b145) b37
  exact u5x5 h.g11.c1516 (neg2 b80) b222 b223 b224 b225

theorem d2445 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 200 ∨ ¬ v 32 ∨ ¬ v 178 ∨ v 95 ∨ v 18 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  have b92 : ¬ v 92 := u1x0 (d2218 v h) 
  have b89 : ¬ v 89 := u1x0 h.g4.c493 
  have b151 : ¬ v 151 := u1x0 h.g6.c943 
  have b101 : ¬ v 101 := u1x0 h.g4.c613 
  have b146 : ¬ v 146 := u1x0 h.g6.c912 
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b9 : v 9 := u3x2 h.g8.c1133 (neg2 b178) (neg2 b125)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b29 : v 29 := u3x2 h.g9.c1310 (neg2 b200) (neg2 b105)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b62 : ¬ v 62 := u2x0 h.g13.c1944 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b102 : ¬ v 102 := u2x1 h.g14.c2145 (neg2 b99)
  have b94 : v 94 := u4x1 h.g4.c531 b93 b95 b96
  have b70 : v 70 := u2x1 h.g4.c540 (neg2 b94)
  have b61 : ¬ v 61 := u2x0 h.g13.c1905 (neg2 b94)
  have b91 : ¬ v 91 := u2x0 h.g13.c1995 (neg2 b94)
  have b5 : v 5 := u3x2 h.g4.c542 (neg2 b94) (neg2 b51)
  have b191 : ¬ v 191 := u2x0 h.g8.c1212 (neg2 b70)
  have b122 : ¬ v 122 := u3x0 h.g5.c757 (neg2 b70) b18
  have b60 : v 60 := u4x1 h.g3.c451 b59 b61 b62
  have b90 : v 90 := u4x1 h.g4.c491 b89 b91 b92
  have b187 : ¬ v 187 := u4x3 h.g13.c1871 (neg2 b60) (neg2 b90) (neg2 b178)
  have b15 : v 15 := u3x2 h.g3.c463 (neg2 b60) (neg2 b70)
  have b69 : v 69 := u2x1 h.g4.c500 (neg2 b90)
  have b107 : ¬ v 107 := u2x0 (d2333 v h) (neg2 b90)
  have b2 : v 2 := u3x2 h.g4.c502 (neg2 b90) (neg2 b51)
  have b147 : ¬ v 147 := u3x0 (d2315 v h) (neg2 b90) (neg2 b69)
  have b16 : v 16 := u3x2 h.g4.c503 (neg2 b90) (neg2 b70)
  have b30 : ¬ v 30 := u4x3 h.g2.c253 (neg2 b15) (neg2 b16) (neg2 b29)
  have b3 : v 3 := u3x2 h.g3.c462 (neg2 b60) (neg2 b69)
  have b6 : v 6 := u3x2 h.g4.c543 (neg2 b94) (neg2 b69)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b16)
  have b17 : ¬ v 17 := u4x3 h.g0.c28 (neg2 b2) (neg2 b5) (neg2 b16)
  have b110 : ¬ v 110 := u3x1 h.g9.c1311 (neg2 b200) b30
  have b31 : ¬ v 31 := u4x3 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b29)
  have b192 : ¬ v 192 := u3x0 h.g8.c1223 (neg2 b125) b19
  have b152 : ¬ v 152 := u3x0 h.g6.c954 (neg2 b70) b17
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b155 : ¬ v 155 := u3x1 h.g9.c1229 (neg2 b193) b18
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b196 : ¬ v 196 := u11x0 (d2443 v h) (neg2 b145) (neg2 b150) b152 b147 (neg2 b2) b122 (neg2 b5) (neg2 b78) (neg2 b125) (neg2 b178)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b154 : ¬ v 154 := u13x0 (d2444 v h) (neg2 b195) (neg2 b145) b31 (neg2 b2) b107 (neg2 b69) b102 (neg2 b9) (neg2 b29) (neg2 b32) (neg2 b105) (neg2 b51)
  have b153 : v 153 := u5x3 h.g6.c941 (neg2 b150) b151 b152 b154
  have b79 : ¬ v 79 := u3x1 h.g7.c963 (neg2 b153) b31
  have b24 : v 24 := u3x2 h.g6.c962 (neg2 b153) (neg2 b78)
  have b103 : ¬ v 103 := u2x0 h.g4.c628 b79
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b104 : v 104 := u4x3 h.g4.c611 b101 b102 b103
  have b148 : ¬ v 148 := u3x0 h.g6.c931 (neg2 b78) b23
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b149 : v 149 := u5x4 h.g6.c910 (neg2 b145) b146 b147 b148
  exact u3x3 h.g6.c939 (neg2 b149) (neg2 b86) b30

theorem d2446 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 127 ∨ v 107 ∨ ¬ v 26 ∨ ¬ v 86 ∨ ¬ v 85 ∨ ¬ v 200 ∨ ¬ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u1x0 h.g4.c653 
  have b126 : ¬ v 126 := u1x0 h.g5.c777 
  have b29 : v 29 := u3x2 h.g9.c1310 (neg2 b200) (neg2 b105)
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b109 : v 109 := u5x4 h.g4.c651 (neg2 b105) b106 b107 b108
  have b129 : v 129 := u5x4 h.g5.c775 (neg2 b125) b126 b127 b128
  have b22 : v 22 := u3x2 h.g5.c679 (neg2 b109) (neg2 b85)
  have b33 : v 33 := u3x2 h.g6.c804 (neg2 b129) (neg2 b86)
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b26) (neg2 b29) (neg2 b33)

theorem d2453 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 61 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr z))
  have b59 : ¬ v 59 := u1x0 h.g3.c453 
  exact u4x4 h.g3.c451 b59 b60 b61 b62

theorem d2454 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr z)
  have b89 : ¬ v 89 := u1x0 h.g4.c493 
  have b92 : ¬ v 92 := u1x0 (d2218 v h) 
  exact u4x4 h.g4.c491 b89 b90 b91 b92

theorem d2455 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 96 ∨ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr z))
  have b93 : ¬ v 93 := u1x0 h.g4.c533 
  exact u4x4 h.g4.c531 b93 b94 b95 b96

theorem d2456 (v : Nat → Prop) (h : Inputs v) : v 100 ∨ v 99 ∨ v 98 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : ¬ v 100 := fun z => rejected (Or.inl z)
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inl z))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr z))
  have b97 : ¬ v 97 := u1x0 h.g4.c573 
  exact u4x4 h.g4.c571 b97 b98 b99 b100

theorem d2457 (v : Nat → Prop) (h : Inputs v) : v 103 ∨ v 104 ∨ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : ¬ v 103 := fun z => rejected (Or.inl z)
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr z))
  have b101 : ¬ v 101 := u1x0 h.g4.c613 
  exact u4x4 h.g4.c611 b101 b102 b103 b104

theorem d2458 (v : Nat → Prop) (h : Inputs v) : v 109 ∨ v 108 ∨ ¬ v 105 ∨ v 107 := by
  apply Classical.byContradiction
  intro rejected
  have b109 : ¬ v 109 := fun z => rejected (Or.inl z)
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b106 : ¬ v 106 := u1x0 h.g4.c653 
  exact u5x5 h.g4.c651 (neg2 b105) b106 b107 b108 b109

theorem d2459 (v : Nat → Prop) (h : Inputs v) : v 113 ∨ v 112 ∨ ¬ v 110 ∨ v 114 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : ¬ v 113 := fun z => rejected (Or.inl z)
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b111 : ¬ v 111 := u1x0 h.g5.c684 
  exact u5x5 h.g5.c682 (neg2 b110) b111 b112 b113 b114

theorem d2460 (v : Nat → Prop) (h : Inputs v) : v 119 ∨ v 118 ∨ v 117 ∨ ¬ v 115 := by
  apply Classical.byContradiction
  intro rejected
  have b119 : ¬ v 119 := fun z => rejected (Or.inl z)
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b116 : ¬ v 116 := u1x0 h.g5.c715 
  exact u5x5 h.g5.c713 (neg2 b115) b116 b117 b118 b119

theorem d2461 (v : Nat → Prop) (h : Inputs v) : v 124 ∨ ¬ v 120 ∨ v 123 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b124 : ¬ v 124 := fun z => rejected (Or.inl z)
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b121 : ¬ v 121 := u1x0 h.g5.c746 
  exact u5x5 h.g5.c744 (neg2 b120) b121 b122 b123 b124

theorem d2462 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 128 ∨ ¬ v 125 ∨ v 129 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inl z))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b126 : ¬ v 126 := u1x0 h.g5.c777 
  exact u5x5 h.g5.c775 (neg2 b125) b126 b127 b128 b129

theorem d2463 (v : Nat → Prop) (h : Inputs v) : v 134 ∨ ¬ v 130 ∨ v 132 := by
  apply Classical.byContradiction
  intro rejected
  have b134 : ¬ v 134 := fun z => rejected (Or.inl z)
  have b130 : v 130 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr z))
  have b131 : ¬ v 131 := u1x0 h.g6.c808 
  have b133 : ¬ v 133 := u1x0 h.g6.c824 
  exact u5x5 h.g6.c806 (neg2 b130) b131 b132 b133 b134

theorem d2464 (v : Nat → Prop) (h : Inputs v) : v 138 ∨ ¬ v 135 ∨ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : ¬ v 138 := fun z => rejected (Or.inl z)
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr z))
  have b136 : ¬ v 136 := u1x0 h.g6.c840 
  have b139 : ¬ v 139 := u1x0 h.g6.c863 
  exact u5x5 h.g6.c838 (neg2 b135) b136 b137 b138 b139

theorem d2465 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 143 ∨ v 144 ∨ v 142 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inl z))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b141 : ¬ v 141 := u1x0 h.g6.c881 
  exact u5x5 h.g6.c879 (neg2 b140) b141 b142 b143 b144

theorem d2466 (v : Nat → Prop) (h : Inputs v) : v 148 ∨ ¬ v 145 ∨ v 149 ∨ v 147 := by
  apply Classical.byContradiction
  intro rejected
  have b148 : ¬ v 148 := fun z => rejected (Or.inl z)
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b146 : ¬ v 146 := u1x0 h.g6.c912 
  exact u5x5 h.g6.c910 (neg2 b145) b146 b147 b148 b149

theorem d2467 (v : Nat → Prop) (h : Inputs v) : v 152 ∨ v 154 ∨ ¬ v 150 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b152 : ¬ v 152 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b151 : ¬ v 151 := u1x0 h.g6.c943 
  exact u5x5 h.g6.c941 (neg2 b150) b151 b152 b153 b154

theorem d2468 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ ¬ v 155 ∨ v 159 ∨ v 157 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b156 : ¬ v 156 := u1x0 h.g7.c974 
  exact u5x5 h.g7.c972 (neg2 b155) b156 b157 b158 b159

theorem d2469 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ v 162 ∨ v 163 ∨ v 164 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b161 : ¬ v 161 := u1x0 h.g7.c1005 
  exact u5x5 h.g7.c1003 (neg2 b160) b161 b162 b163 b164

theorem d2470 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 165 ∨ v 167 := by
  apply Classical.byContradiction
  intro rejected
  have b169 : ¬ v 169 := fun z => rejected (Or.inl z)
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr z))
  have b166 : ¬ v 166 := u1x0 h.g7.c1036 
  have b168 : ¬ v 168 := u1x0 h.g7.c1052 
  exact u5x5 h.g7.c1034 (neg2 b165) b166 b167 b168 b169

theorem d2471 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 173 ∨ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr z))
  have b171 : ¬ v 171 := u1x0 h.g7.c1068 
  have b174 : ¬ v 174 := u1x0 h.g7.c1091 
  exact u5x5 h.g7.c1066 (neg2 b170) b171 b172 b173 b174

theorem d2472 (v : Nat → Prop) (h : Inputs v) : v 223 ∨ v 225 ∨ ¬ v 80 ∨ v 222 := by
  apply Classical.byContradiction
  intro rejected
  have b223 : ¬ v 223 := fun z => rejected (Or.inl z)
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b224 : ¬ v 224 := u1x0 h.g11.c1540 
  exact u5x5 h.g11.c1516 (neg2 b80) b222 b223 b224 b225

theorem d2473 (v : Nat → Prop) (h : Inputs v) : v 227 ∨ v 228 ∨ v 226 ∨ ¬ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b227 : ¬ v 227 := fun z => rejected (Or.inl z)
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b229 : ¬ v 229 := u1x0 h.g11.c1585 
  exact u5x5 h.g11.c1554 (neg2 b81) b226 b227 b228 b229

theorem d2474 (v : Nat → Prop) (h : Inputs v) : v 251 ∨ ¬ v 87 ∨ v 250 ∨ v 253 := by
  apply Classical.byContradiction
  intro rejected
  have b251 : ¬ v 251 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b252 : ¬ v 252 := u1x0 h.g12.c1809 
  exact u5x5 h.g12.c1785 (neg2 b87) b250 b251 b252 b253

theorem d2475 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 255 ∨ v 256 ∨ v 254 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inl z))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b257 : ¬ v 257 := u1x0 h.g13.c1854 
  exact u5x5 h.g12.c1823 (neg2 b88) b254 b255 b256 b257

theorem d2476 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ v 94 ∨ ¬ v 55 ∨ ¬ v 100 ∨ ¬ v 26 ∨ ¬ v 104 ∨ ¬ v 29 ∨ ¬ v 105 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b254 : ¬ v 254 := u2x0 h.g12.c1825 (neg2 b51)
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b88 : v 88 := u2x1 h.g7.c965 (neg2 b154)
  have b24 : v 24 := u3x2 h.g7.c969 (neg2 b154) (neg2 b85)
  have b96 : ¬ v 96 := u3x0 (d2236 v h) (neg2 b154) (neg2 b104)
  have b31 : v 31 := u3x2 h.g7.c970 (neg2 b154) (neg2 b86)
  have b46 : v 46 := u3x2 h.g4.c601 (neg2 b100) (neg2 b88)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b43 : ¬ v 43 := u4x2 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b46)
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b256 : ¬ v 256 := u3x0 h.g13.c1847 (neg2 b105) b43
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b170 : ¬ v 170 := u8x1 (d2355 v h) (neg2 b88) b256 (neg2 b95) (neg2 b26) (neg2 b24) (neg2 b104) b254
  exact u2x2 h.g12.c1741 (neg2 b245) b170

theorem d2478 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 191 ∨ v 119 ∨ ¬ v 77 ∨ v 152 ∨ v 117 ∨ v 154 ∨ v 190 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b153 : ¬ v 153 := u3x0 h.g6.c961 (neg2 b77) b17
  have b118 : ¬ v 118 := u3x0 h.g5.c733 (neg2 b77) b17
  have b150 : ¬ v 150 := u4x2 (d2467 v h) b152 b154 b153
  have b115 : ¬ v 115 := u4x3 (d2460 v h) b119 b118 b117
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d2481 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 107 ∨ ¬ v 91 ∨ ¬ v 241 ∨ ¬ v 178 ∨ ¬ v 96 ∨ ¬ v 85 ∨ ¬ v 69 ∨ ¬ v 31 ∨ ¬ v 29 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b3 : v 3 := u3x2 h.g5.c663 (neg2 b107) (neg2 b69)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d2375 v h) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b38 : ¬ v 38 := u4x3 h.g3.c380 (neg2 b29) (neg2 b31) (neg2 b36)
  have b87 : ¬ v 87 := u3x1 h.g4.c560 (neg2 b96) b38
  have b114 : ¬ v 114 := u2x0 h.g5.c706 b87
  have b4 : v 4 := u5x0 (d2272 v h) b114 b149 (neg2 b76) (neg2 b69)
  have b2 : ¬ v 2 := u4x1 h.g0.c1 (neg2 b1) (neg2 b3) (neg2 b4)
  have b37 : ¬ v 37 := u4x3 h.g1.c190 (neg2 b3) (neg2 b4) (neg2 b36)
  have b112 : ¬ v 112 := u3x0 h.g5.c693 (neg2 b51) b2
  have b110 : ¬ v 110 := u3x1 h.g8.c1130 (neg2 b178) b2
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  have b188 : ¬ v 188 := u2x0 h.g8.c1174 b110
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b23 : v 23 := u8x0 (d2395 v h) b113 b112 b196 b244 b25 (neg2 b51) (neg2 b85)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b16 : ¬ v 16 := u4x0 h.g2.c240 (neg2 b19) (neg2 b23) (neg2 b26)
  exact u3x3 h.g11.c1706 (neg2 b241) (neg2 b145) b16

theorem d2482 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 91 ∨ ¬ v 241 ∨ ¬ v 178 ∨ ¬ v 96 ∨ ¬ v 85 ∨ ¬ v 69 ∨ ¬ v 31 ∨ ¬ v 29 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d2375 v h) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b62 : ¬ v 62 := u3x0 h.g4.c478 (neg2 b85) b22
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b73 : v 73 := u2x1 h.g4.c660 (neg2 b107)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b3 : v 3 := u3x2 h.g5.c663 (neg2 b107) (neg2 b69)
  have b36 : ¬ v 36 := u11x0 (d2481 v h) (neg2 b107) (neg2 b91) (neg2 b241) (neg2 b178) (neg2 b96) (neg2 b85) (neg2 b69) (neg2 b31) (neg2 b29) (neg2 b51)
  have b60 : ¬ v 60 := u3x0 h.g3.c466 (neg2 b73) b36
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b30 : ¬ v 30 := u4x3 h.g0.c64 (neg2 b1) (neg2 b2) (neg2 b29)
  have b114 : v 114 := u5x1 (d2272 v h) b4 b149 (neg2 b76) (neg2 b69)
  exact u3x3 h.g5.c711 (neg2 b114) (neg2 b86) b30

theorem d2483 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 245 ∨ ¬ v 241 ∨ ¬ v 191 ∨ v 244 ∨ v 196 ∨ ¬ v 96 ∨ ¬ v 85 ∨ ¬ v 69 ∨ v 222 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b245 : v 245 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b191 : v 191 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b20 : v 20 := u5x0 (d2330 v h) (neg2 b241) (neg2 b191) (neg2 b80) b222
  have b27 : ¬ v 27 := u4x3 h.g2.c250 (neg2 b19) (neg2 b20) (neg2 b26)
  have b165 : ¬ v 165 := u3x1 h.g12.c1747 (neg2 b245) b27
  have b57 : ¬ v 57 := u7x0 (d2332 v h) b244 b196 b27 b25 (neg2 b85) (neg2 b69)
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b223 : ¬ v 223 := u2x0 h.g11.c1531 b57
  exact u4x4 (d2472 v h) b223 b225 (neg2 b80) b222

theorem d2484 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 241 ∨ ¬ v 178 ∨ ¬ v 96 ∨ ¬ v 85 ∨ ¬ v 69 ∨ ¬ v 31 ∨ ¬ v 29 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b91 : ¬ v 91 := u10x1 (d2482 v h) (neg2 b107) (neg2 b241) (neg2 b178) (neg2 b96) (neg2 b85) (neg2 b69) (neg2 b31) (neg2 b29) (neg2 b51)
  exact u2x2 (d2454 v h) b90 b91

theorem d2485 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 193 ∨ ¬ v 96 ∨ ¬ v 85 ∨ ¬ v 69 ∨ ¬ v 31 ∨ ¬ v 29 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b109 : ¬ v 109 := u3x0 h.g5.c679 (neg2 b85) b22
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b238 : ¬ v 238 := u2x0 h.g11.c1676 (neg2 b51)
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b240 : ¬ v 240 := u3x0 h.g11.c1698 (neg2 b105) b15
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b239 : ¬ v 239 := u3x0 h.g11.c1693 (neg2 b54) b17
  have b241 : v 241 := u5x4 h.g11.c1674 (neg2 b84) b238 b239 b240
  have b170 : v 170 := u2x1 h.g11.c1704 (neg2 b241)
  have b107 : ¬ v 107 := u9x0 (d2484 v h) (neg2 b241) (neg2 b178) (neg2 b96) (neg2 b85) (neg2 b69) (neg2 b31) (neg2 b29) (neg2 b51)
  have b108 : v 108 := u4x1 (d2458 v h) b109 (neg2 b105) b107
  have b80 : v 80 := u2x1 h.g5.c668 (neg2 b108)
  have b245 : ¬ v 245 := u10x1 (d2483 v h) (neg2 b80) (neg2 b241) (neg2 b191) b244 b196 (neg2 b96) (neg2 b85) (neg2 b69) b222
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b58 : v 58 := u2x1 h.g12.c1726 (neg2 b243)
  have b55 : ¬ v 55 := u3x1 h.g12.c1731 (neg2 b243) b25
  have b21 : v 21 := u3x2 h.g8.c1218 (neg2 b191) (neg2 b58)
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b28 : ¬ v 28 := u4x3 h.g2.c251 (neg2 b19) (neg2 b21) (neg2 b26)
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  exact u3x3 h.g9.c1277 (neg2 b197) (neg2 b170) b28

theorem d2486 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 244 ∨ v 196 ∨ v 22 ∨ v 25 ∨ ¬ v 85 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b245 : ¬ v 245 := u3x0 h.g12.c1742 (neg2 b140) b22
  have b197 : ¬ v 197 := u3x0 h.g9.c1272 (neg2 b140) b22
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : ¬ v 55 := u3x1 h.g12.c1731 (neg2 b243) b25
  exact u2x2 h.g9.c1256 (neg2 b195) b55

theorem d2487 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 58 ∨ ¬ v 15 ∨ ¬ v 105 ∨ ¬ v 135 ∨ ¬ v 96 ∨ ¬ v 69 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : ¬ v 193 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b187 : ¬ v 187 := u2x0 h.g8.c1167 (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b145 : ¬ v 145 := u7x2 (d2283 v h) (neg2 b58) b193 (neg2 b96) (neg2 b31) (neg2 b69) (neg2 b135)
  have b21 : v 21 := u5x0 (d2186 v h) b193 b190 (neg2 b58) (neg2 b135)
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b3 : v 3 := u3x2 h.g8.c1175 (neg2 b188) (neg2 b105)
  have b14 : v 14 := u3x2 h.g8.c1180 (neg2 b188) (neg2 b135)
  exact u4x4 h.g1.c132 (neg2 b3) (neg2 b14) (neg2 b15) (neg2 b21)

theorem d2488 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 80 ∨ ¬ v 15 ∨ ¬ v 105 ∨ ¬ v 135 ∨ ¬ v 96 ∨ ¬ v 85 ∨ ¬ v 69 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b22 : ¬ v 22 := u4x2 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b26)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b88 : ¬ v 88 := u5x0 (d2375 v h) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b154 : ¬ v 154 := u3x1 (d2236 v h) (neg2 b96) (neg2 b104)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b58 : v 58 := u2x1 h.g12.c1726 (neg2 b243)
  have b55 : ¬ v 55 := u3x1 h.g12.c1731 (neg2 b243) b25
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b38 : ¬ v 38 := u12x0 (d2341 v h) (neg2 b155) (neg2 b26) (neg2 b160) (neg2 b18) (neg2 b80) (neg2 b24) (neg2 b19) (neg2 b31) (neg2 b32) b88 (neg2 b51)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b153 : ¬ v 153 := u3x0 h.g7.c964 (neg2 b80) b38
  have b193 : v 193 := u8x0 (d2487 v h) (neg2 b58) (neg2 b15) (neg2 b105) (neg2 b135) (neg2 b96) (neg2 b69) (neg2 b51)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b90 : ¬ v 90 := u11x10 (d2342 v h) b38 (neg2 b150) (neg2 b85) (neg2 b247) (neg2 b80) b109 b25 (neg2 b24) (neg2 b31) b88
  have b6 : v 6 := u3x2 h.g6.c953 (neg2 b152) (neg2 b69)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : ¬ v 76 := u8x7 (d2373 v h) (neg2 b197) b159 (neg2 b104) (neg2 b100) (neg2 b193) (neg2 b51) (neg2 b6)
  exact u2x2 h.g4.c508 (neg2 b91) b76

theorem d2490 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 249 ∨ ¬ v 245 ∨ ¬ v 31 ∨ ¬ v 24 := by
  apply Classical.byContradiction
  intro rejected
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b249 : v 249 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b245 : v 245 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x2 h.g12.c1747 (neg2 b245) (neg2 b165)
  have b34 : v 34 := u3x2 h.g12.c1784 (neg2 b249) (neg2 b165)
  exact u4x4 h.g2.c329 (neg2 b24) (neg2 b27) (neg2 b31) (neg2 b34)

theorem d2491 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ ¬ v 56 ∨ ¬ v 54 ∨ ¬ v 26 ∨ ¬ v 24 := by
  apply Classical.byContradiction
  intro rejected
  have b223 : v 223 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : v 40 := u3x2 h.g11.c1537 (neg2 b223) (neg2 b56)
  have b38 : v 38 := u3x2 h.g11.c1535 (neg2 b223) (neg2 b54)
  exact u4x4 h.g3.c349 (neg2 b24) (neg2 b26) (neg2 b38) (neg2 b40)

theorem d2492 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 178 ∨ ¬ v 245 ∨ ¬ v 15 ∨ ¬ v 105 ∨ ¬ v 26 ∨ ¬ v 24 ∨ ¬ v 96 ∨ ¬ v 69 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b245 : v 245 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b22 : ¬ v 22 := u4x2 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b26)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b155 : ¬ v 155 := u3x1 h.g12.c1745 (neg2 b245) b25
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b192 : ¬ v 192 := u4x2 h.g13.c2098 (neg2 b96) (neg2 b100) (neg2 b195)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b193 : ¬ v 193 := u4x2 h.g13.c2099 (neg2 b96) (neg2 b100) (neg2 b195)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b13 : v 13 := u3x2 h.g8.c1135 (neg2 b178) (neg2 b135)
  have b58 : ¬ v 58 := u8x1 (d2487 v h) b193 (neg2 b15) (neg2 b105) (neg2 b135) (neg2 b96) (neg2 b69) (neg2 b51)
  have b247 : ¬ v 247 := u2x0 h.g12.c1763 b58
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b160 : ¬ v 160 := u3x1 h.g12.c1783 (neg2 b249) b33
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b165 : ¬ v 165 := u5x0 (d2490 v h) (neg2 b249) (neg2 b245) (neg2 b31) (neg2 b24)
  have b225 : ¬ v 225 := u2x0 h.g11.c1547 b165
  have b223 : ¬ v 223 := u5x0 (d2491 v h) (neg2 b56) (neg2 b54) (neg2 b26) (neg2 b24)
  have b80 : ¬ v 80 := u4x2 (d2472 v h) b223 b225 b222
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b138 : ¬ v 138 := u2x0 h.g6.c855 b80
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b137 : v 137 := u3x2 (d2464 v h) b138 (neg2 b135)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b3 : v 3 := u3x2 h.g5.c663 (neg2 b107) (neg2 b69)
  have b14 : v 14 := u3x2 h.g6.c850 (neg2 b137) (neg2 b69)
  exact u4x4 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3) (neg2 b14)

theorem d2493 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 243 ∨ ¬ v 105 ∨ ¬ v 96 ∨ ¬ v 85 ∨ ¬ v 69 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d2375 v h) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)
  have b164 : ¬ v 164 := u2x0 h.g7.c1027 b88
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b207 : ¬ v 207 := u2x0 h.g10.c1384 (neg2 b69)
  have b246 : ¬ v 246 := u2x0 h.g12.c1750 (neg2 b51)
  have b242 : ¬ v 242 := u2x0 h.g11.c1713 (neg2 b51)
  have b238 : ¬ v 238 := u2x0 h.g11.c1676 (neg2 b51)
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b22 : ¬ v 22 := u4x2 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b26)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b140 : ¬ v 140 := u7x0 (d2486 v h) b244 b196 b22 b25 (neg2 b85) (neg2 b51)
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b155 : ¬ v 155 := u3x1 h.g12.c1745 (neg2 b245) b25
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b193 : ¬ v 193 := u4x2 h.g13.c2099 (neg2 b96) (neg2 b100) (neg2 b195)
  have b192 : ¬ v 192 := u4x2 h.g13.c2098 (neg2 b96) (neg2 b100) (neg2 b195)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b239 : ¬ v 239 := u3x0 h.g11.c1693 (neg2 b54) b17
  have b135 : ¬ v 135 := u10x0 (d2492 v h) (neg2 b178) (neg2 b245) (neg2 b15) (neg2 b105) (neg2 b26) (neg2 b24) (neg2 b96) (neg2 b69) (neg2 b51)
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  have b241 : v 241 := u5x4 h.g11.c1674 (neg2 b84) b238 b239 b240
  have b80 : ¬ v 80 := u10x0 (d2483 v h) (neg2 b245) (neg2 b241) (neg2 b191) b244 b196 (neg2 b96) (neg2 b85) (neg2 b69) b222
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b128 : ¬ v 128 := u2x0 h.g5.c792 b80
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b3 : v 3 := u3x2 h.g5.c663 (neg2 b107) (neg2 b69)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b9 : ¬ v 9 := u4x1 h.g0.c25 (neg2 b1) (neg2 b15) (neg2 b19)
  have b10 : ¬ v 10 := u4x1 h.g1.c130 (neg2 b3) (neg2 b15) (neg2 b19)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b127 : ¬ v 127 := u3x0 h.g5.c786 (neg2 b51) b9
  have b162 : ¬ v 162 := u3x0 h.g7.c1014 (neg2 b51) b9
  have b163 : ¬ v 163 := u3x0 h.g7.c1022 (neg2 b76) b10
  have b160 : ¬ v 160 := u4x0 (d2469 v h) b162 b163 b164
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b247 : ¬ v 247 := u7x1 (d2385 v h) b33 b201 b128 (neg2 b86) b127 b198
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b165 : ¬ v 165 := u5x0 (d2490 v h) (neg2 b249) (neg2 b245) (neg2 b31) (neg2 b24)
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b11 : v 11 := u3x2 h.g8.c1134 (neg2 b178) (neg2 b130)
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  exact u3x3 h.g6.c818 (neg2 b132) (neg2 b69) b12

theorem d2495 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 249 ∨ ¬ v 245 ∨ ¬ v 96 := by
  apply Classical.byContradiction
  intro rejected
  have b145 : v 145 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b249 : v 249 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b245 : v 245 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b23 : v 23 := u3x2 h.g12.c1743 (neg2 b245) (neg2 b145)
  have b30 : v 30 := u3x2 h.g12.c1780 (neg2 b249) (neg2 b145)
  exact u4x4 h.g2.c322 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d2496 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 3 ∨ ¬ v 105 ∨ ¬ v 191 ∨ ¬ v 51 ∨ v 244 ∨ ¬ v 54 ∨ v 113 ∨ ¬ v 96 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b191 : v 191 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b6 : v 6 := u3x2 h.g8.c1169 (neg2 b187) (neg2 b54)
  have b112 : ¬ v 112 := u2x0 h.g5.c692 (neg2 b53)
  have b16 : v 16 := u3x2 h.g8.c1214 (neg2 b191) (neg2 b53)
  have b22 : ¬ v 22 := u4x2 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b24)
  have b23 : ¬ v 23 := u4x2 h.g2.c240 (neg2 b16) (neg2 b19) (neg2 b26)
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  exact u8x8 (d2395 v h) b23 b113 b112 b196 b244 b25 (neg2 b51) (neg2 b85)

theorem d2497 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 76 ∨ ¬ v 1 ∨ ¬ v 178 ∨ ¬ v 191 ∨ ¬ v 51 ∨ v 189 ∨ v 201 ∨ v 209 ∨ v 244 ∨ ¬ v 54 ∨ v 113 ∨ ¬ v 96 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : v 191 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g9.c1288 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b187 : ¬ v 187 := u9x0 (d2496 v h) (neg2 b3) (neg2 b105) (neg2 b191) (neg2 b51) b244 (neg2 b54) b113 (neg2 b96)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b2 : v 2 := u3x2 h.g8.c1130 (neg2 b178) (neg2 b110)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b208 : ¬ v 208 := u3x0 h.g10.c1393 (neg2 b110) b4
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b6 : v 6 := u3x2 h.g10.c1387 (neg2 b207) (neg2 b54)
  have b20 : v 20 := u3x2 h.g8.c1217 (neg2 b191) (neg2 b57)
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b34 : ¬ v 34 := u4x3 h.g2.c269 (neg2 b18) (neg2 b20) (neg2 b32)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b199 : ¬ v 199 := u3x0 h.g9.c1307 (neg2 b57) b34
  exact u4x4 h.g9.c1286 b198 b199 b200 b201

theorem d2498 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 15 ∨ ¬ v 51 ∨ v 189 ∨ v 201 ∨ v 209 ∨ v 244 ∨ ¬ v 54 ∨ v 80 ∨ ¬ v 96 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b109 : ¬ v 109 := u3x0 h.g5.c678 (neg2 b84) b15
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b186 : ¬ v 186 := u2x0 h.g8.c1153 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b118 : ¬ v 118 := u2x0 h.g5.c730 b80
  have b117 : ¬ v 117 := u2x0 h.g5.c723 (neg2 b54)
  have b115 : ¬ v 115 := u4x3 (d2460 v h) b119 b118 b117
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b150 : ¬ v 150 := u3x1 h.g11.c1707 (neg2 b241) b17
  have b140 : ¬ v 140 := u3x1 h.g11.c1705 (neg2 b241) b15
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : ¬ v 3 := u13x0 (d2497 v h) (neg2 b76) (neg2 b1) (neg2 b178) (neg2 b191) (neg2 b51) b189 b201 b209 b244 (neg2 b54) b113 (neg2 b96)
  have b188 : ¬ v 188 := u3x0 h.g8.c1175 (neg2 b105) b3
  have b208 : ¬ v 208 := u3x0 h.g10.c1392 (neg2 b105) b3
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b4 : v 4 := u3x2 h.g10.c1386 (neg2 b207) (neg2 b53)
  have b16 : v 16 := u3x2 h.g8.c1214 (neg2 b191) (neg2 b53)
  have b12 : v 12 := u3x2 h.g8.c1172 (neg2 b187) (neg2 b57)
  have b20 : v 20 := u3x2 h.g8.c1217 (neg2 b191) (neg2 b57)
  exact u4x4 h.g1.c136 (neg2 b4) (neg2 b12) (neg2 b16) (neg2 b20)

theorem d2500 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 189 ∨ v 225 ∨ v 209 ∨ v 201 ∨ v 197 ∨ ¬ v 29 ∨ v 179 ∨ ¬ v 96 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b102 : ¬ v 102 := u2x1 h.g13.c2123 (neg2 b96)
  have b103 : ¬ v 103 := u2x1 h.g13.c2124 (neg2 b96)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b98 : ¬ v 98 := u2x1 h.g13.c2093 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b190 : ¬ v 190 := u2x0 h.g8.c1198 (neg2 b51)
  have b194 : ¬ v 194 := u2x0 h.g9.c1243 (neg2 b51)
  have b222 : ¬ v 222 := u2x0 h.g11.c1518 (neg2 b51)
  have b238 : ¬ v 238 := u2x0 h.g11.c1676 (neg2 b51)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b240 : ¬ v 240 := u3x0 h.g11.c1698 (neg2 b105) b15
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b193 : ¬ v 193 := u4x2 h.g13.c2099 (neg2 b96) (neg2 b100) (neg2 b195)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b239 : ¬ v 239 := u3x0 h.g11.c1693 (neg2 b54) b17
  have b241 : v 241 := u5x4 h.g11.c1674 (neg2 b84) b238 b239 b240
  have b80 : v 80 := u10x8 (d2498 v h) (neg2 b241) b15 (neg2 b51) b189 b201 b209 b244 (neg2 b54) (neg2 b96)
  have b223 : v 223 := u4x0 (d2472 v h) b225 (neg2 b80) b222
  have b20 : v 20 := u5x0 (d2330 v h) (neg2 b241) (neg2 b191) (neg2 b80) b222
  have b57 : v 57 := u2x1 h.g11.c1531 (neg2 b223)
  have b27 : ¬ v 27 := u4x3 h.g2.c250 (neg2 b19) (neg2 b20) (neg2 b26)
  exact u3x3 h.g9.c1262 (neg2 b195) (neg2 b57) b27

theorem d2501 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 110 ∨ ¬ v 91 ∨ ¬ v 61 ∨ v 225 ∨ ¬ v 29 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u3x2 h.g3.c469 (neg2 b61) (neg2 b76)
  have b37 : v 37 := u3x2 h.g4.c513 (neg2 b91) (neg2 b80)
  have b36 : v 36 := u3x2 h.g4.c473 (neg2 b61) (neg2 b80)
  have b30 : ¬ v 30 := u4x1 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b4 : ¬ v 4 := u4x1 h.g1.c190 (neg2 b3) (neg2 b36) (neg2 b37)
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b113 : ¬ v 113 := u3x0 h.g5.c701 (neg2 b76) b4
  have b112 : v 112 := u4x1 (d2459 v h) b113 (neg2 b110) b114
  have b73 : v 73 := u2x1 h.g5.c691 (neg2 b112)
  have b222 : ¬ v 222 := u2x0 h.g11.c1523 (neg2 b73)
  have b223 : ¬ v 223 := u2x0 h.g11.c1532 (neg2 b73)
  exact u4x4 (d2472 v h) b223 b225 (neg2 b80) b222

theorem d2502 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 196 ∨ ¬ v 105 ∨ v 8 ∨ ¬ v 91 ∨ ¬ v 61 ∨ v 189 ∨ v 225 ∨ v 209 ∨ v 197 ∨ v 109 ∨ ¬ v 29 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b186 : ¬ v 186 := u4x3 h.g13.c1877 (neg2 b61) (neg2 b91) (neg2 b178)
  have b187 : ¬ v 187 := u4x3 h.g13.c1879 (neg2 b61) (neg2 b91) (neg2 b178)
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b80 : ¬ v 80 := u7x0 (d2501 v h) (neg2 b110) (neg2 b91) (neg2 b61) b225 (neg2 b29) (neg2 b86)
  have b108 : ¬ v 108 := u2x0 h.g5.c668 b80
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b73 : v 73 := u2x1 h.g4.c660 (neg2 b107)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b207 : ¬ v 207 := u3x0 h.g10.c1388 (neg2 b55) b8
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b4 : v 4 := u3x2 h.g10.c1393 (neg2 b208) (neg2 b110)
  have b11 : v 11 := u3x2 h.g8.c1134 (neg2 b178) (neg2 b130)
  have b12 : v 12 := u3x2 h.g8.c1179 (neg2 b188) (neg2 b130)
  exact u4x4 h.g0.c10 (neg2 b2) (neg2 b11) (neg2 b4) (neg2 b12)

theorem d2503 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 160 ∨ ¬ v 203 ∨ ¬ v 100 ∨ ¬ v 2 ∨ v 246 ∨ v 206 ∨ v 248 ∨ ¬ v 4 ∨ ¬ v 104 ∨ ¬ v 76 ∨ v 209 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b203 : v 203 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b57 : v 57 := u2x1 h.g9.c1346 (neg2 b203)
  have b132 : ¬ v 132 := u2x0 h.g6.c816 (neg2 b57)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b130 : ¬ v 130 := u3x1 (d2463 v h) b134 b132
  have b249 : ¬ v 249 := u3x0 h.g12.c1783 (neg2 b160) b33
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b14 : v 14 := u3x2 h.g10.c1390 (neg2 b207) (neg2 b58)
  have b13 : v 13 := u3x2 h.g10.c1353 (neg2 b203) (neg2 b58)
  exact u4x4 h.g0.c11 (neg2 b2) (neg2 b13) (neg2 b4) (neg2 b14)

theorem d2504 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 2 ∨ ¬ v 75 ∨ ¬ v 4 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  exact u4x4 h.g0.c7 (neg2 b2) (neg2 b5) (neg2 b4) (neg2 b6)

theorem d2505 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 8 ∨ ¬ v 100 ∨ ¬ v 84 ∨ ¬ v 2 ∨ ¬ v 75 ∨ v 246 ∨ v 206 ∨ v 202 ∨ v 198 ∨ v 194 ∨ v 248 ∨ v 200 ∨ ¬ v 4 ∨ ¬ v 104 ∨ ¬ v 76 ∨ v 165 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  have b57 : v 57 := u2x1 h.g10.c1383 (neg2 b207)
  have b55 : ¬ v 55 := u3x1 h.g10.c1388 (neg2 b207) b8
  have b132 : ¬ v 132 := u2x0 h.g6.c816 (neg2 b57)
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b130 : ¬ v 130 := u3x1 (d2463 v h) b134 b132
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b204 : ¬ v 204 := u2x0 h.g10.c1354 b130
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b203 : v 203 := u5x2 h.g9.c1331 (neg2 b75) b202 b204 b205
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  exact u12x12 (d2503 v h) (neg2 b84) (neg2 b160) (neg2 b203) (neg2 b100) (neg2 b2) b246 b206 b248 (neg2 b4) (neg2 b104) (neg2 b76) b209

theorem d2508 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 204 ∨ ¬ v 51 ∨ v 144 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b142 : ¬ v 142 := u3x0 h.g6.c890 (neg2 b51) b1
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b105 : ¬ v 105 := u3x1 h.g10.c1355 (neg2 b204) b1
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  exact u4x4 h.g7.c1106 b176 b177 b178 b179

theorem d2509 (v : Nat → Prop) (h : Inputs v) : v 165 ∨ ¬ v 60 ∨ v 144 ∨ v 134 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 4 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b165 : ¬ v 165 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b203 : ¬ v 203 := u2x0 h.g9.c1347 (neg2 b51)
  have b202 : ¬ v 202 := u2x0 h.g9.c1333 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b204 : v 204 := u5x3 h.g9.c1331 (neg2 b75) b202 b203 b205
  have b130 : v 130 := u2x1 h.g10.c1354 (neg2 b204)
  have b132 : v 132 := u3x2 (d2463 v h) b134 (neg2 b130)
  have b57 : ¬ v 57 := u2x1 h.g6.c816 (neg2 b132)
  have b11 : v 11 := u3x2 h.g6.c817 (neg2 b132) (neg2 b51)
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b1 : v 1 := u5x0 (d2508 v h) (neg2 b204) (neg2 b51) b144 (neg2 b75)
  have b3 : ¬ v 3 := u4x2 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b4)
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b105 : ¬ v 105 := u3x1 h.g10.c1392 (neg2 b208) b3
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b74 : v 74 := u2x1 h.g6.c888 (neg2 b142)
  have b48 : v 48 := u3x2 h.g6.c822 (neg2 b132) (neg2 b74)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  exact u4x4 h.g1.c110 (neg2 b1) (neg2 b11) (neg2 b43) (neg2 b48)

theorem d2510 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 179 ∨ v 3 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b209 : ¬ v 209 := u3x0 h.g10.c1399 (neg2 b140) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b206 : ¬ v 206 := u2x0 h.g10.c1370 (neg2 b51)
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b95 : ¬ v 95 := u5x0 (d2504 v h) (neg2 b2) (neg2 b75) (neg2 b4) (neg2 b76)
  have b143 : ¬ v 143 := u3x0 h.g6.c898 (neg2 b76) b3
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b88 : ¬ v 88 := u5x0 (d2375 v h) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b165 : v 165 := u8x0 (d2509 v h) (neg2 b60) b144 b134 (neg2 b75) (neg2 b2) (neg2 b4) (neg2 b76)
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b11 : v 11 := u3x2 h.g8.c1141 (neg2 b179) (neg2 b165)
  have b74 : v 74 := u2x1 h.g6.c888 (neg2 b142)
  have b1 : v 1 := u3x2 h.g6.c890 (neg2 b142) (neg2 b51)
  have b57 : ¬ v 57 := u2x1 h.g7.c1044 (neg2 b167)
  have b43 : v 43 := u3x2 h.g3.c467 (neg2 b60) (neg2 b74)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b11) (neg2 b43)
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b132 : ¬ v 132 := u3x0 h.g6.c822 (neg2 b74) b48
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b130 : ¬ v 130 := u3x1 (d2463 v h) b134 b132
  exact u2x2 h.g10.c1391 (neg2 b208) b130

theorem d2511 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr z)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : ¬ v 61 := u3x0 h.g3.c469 (neg2 b76) b3
  exact u3x3 (d2453 v h) b60 b61 b62

theorem d2513 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 1 ∨ ¬ v 167 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b167 : v 167 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b11 : v 11 := u3x2 h.g7.c1045 (neg2 b167) (neg2 b51)
  have b36 : v 36 := u3x2 h.g3.c466 (neg2 b60) (neg2 b73)
  have b41 : v 41 := u3x2 h.g7.c1050 (neg2 b167) (neg2 b73)
  exact u4x4 h.g0.c89 (neg2 b1) (neg2 b11) (neg2 b36) (neg2 b41)

theorem d2514 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 84 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : v 29 := u3x2 h.g5.c680 (neg2 b109) (neg2 b86)
  have b15 : v 15 := u3x2 h.g5.c678 (neg2 b109) (neg2 b84)
  exact u4x4 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b29) (neg2 b32)

theorem d2515 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : v 60 := u2x0 (d2511 v h) b3
  have b51 : v 51 := u2x1 h.g3.c460 (neg2 b60)
  have b69 : ¬ v 69 := u3x1 h.g3.c462 (neg2 b60) b3
  have b179 : ¬ v 179 := u6x1 (d2510 v h) (neg2 b60) b3 (neg2 b75) (neg2 b2) (neg2 b4)
  have b176 : ¬ v 176 := u2x0 h.g7.c1108 (neg2 b51)
  have b177 : ¬ v 177 := u2x0 h.g8.c1122 (neg2 b51)
  have b90 : ¬ v 90 := u2x0 h.g4.c500 b69
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b95 : ¬ v 95 := u5x0 (d2504 v h) (neg2 b2) (neg2 b75) (neg2 b4) (neg2 b76)
  have b108 : ¬ v 108 := u3x0 h.g5.c670 (neg2 b76) b3
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b88 : ¬ v 88 := u5x0 (d2375 v h) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b165 : v 165 := u8x0 (d2509 v h) (neg2 b60) b144 b134 (neg2 b75) (neg2 b2) (neg2 b4) (neg2 b76)
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b107 : v 107 := u4x3 (d2458 v h) b109 b108 (neg2 b105)
  have b73 : v 73 := u2x1 h.g4.c660 (neg2 b107)
  have b1 : v 1 := u3x2 h.g5.c662 (neg2 b107) (neg2 b51)
  exact u4x4 (d2513 v h) (neg2 b73) (neg2 b1) (neg2 b167) (neg2 b60)

theorem d2516 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 114 ∨ v 187 ∨ v 112 ∨ ¬ v 41 ∨ ¬ v 165 ∨ ¬ v 107 ∨ ¬ v 2 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b73 : v 73 := u2x1 h.g4.c660 (neg2 b107)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b12 : ¬ v 12 := u4x3 h.g0.c10 (neg2 b2) (neg2 b11) (neg2 b4)
  have b37 : ¬ v 37 := u4x2 h.g0.c94 (neg2 b2) (neg2 b11) (neg2 b41)
  have b189 : ¬ v 189 := u3x0 h.g8.c1186 (neg2 b165) b12
  have b80 : ¬ v 80 := u3x1 h.g4.c513 (neg2 b91) b37
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b113 : ¬ v 113 := u2x0 h.g5.c699 b80
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  exact u4x4 (d2459 v h) b113 b112 (neg2 b110) b114

theorem d2517 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 178 ∨ v 112 ∨ v 207 ∨ ¬ v 41 ∨ ¬ v 165 ∨ ¬ v 105 ∨ ¬ v 24 ∨ ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 85 ∨ ¬ v 31 ∨ ¬ v 84 ∨ ¬ v 107 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : v 178 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b51 : ¬ v 51 := u3x1 h.g5.c662 (neg2 b107) b1
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b187 : ¬ v 187 := u4x3 h.g13.c1879 (neg2 b61) (neg2 b91) (neg2 b178)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b17 : ¬ v 17 := u4x0 h.g2.c264 (neg2 b18) (neg2 b31) (neg2 b32)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b73 : v 73 := u2x1 h.g4.c660 (neg2 b107)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b30 : ¬ v 30 := u4x3 h.g1.c169 (neg2 b3) (neg2 b4) (neg2 b29)
  have b6 : ¬ v 6 := u4x1 h.g1.c170 (neg2 b3) (neg2 b29) (neg2 b31)
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b240 : ¬ v 240 := u3x0 h.g11.c1698 (neg2 b105) b15
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b244 : ¬ v 244 := u3x0 h.g12.c1735 (neg2 b105) b22
  have b114 : ¬ v 114 := u3x0 h.g5.c711 (neg2 b86) b30
  have b11 : ¬ v 11 := u9x0 (d2516 v h) b114 b187 b112 (neg2 b41) (neg2 b165) (neg2 b107) (neg2 b2) (neg2 b4)
  have b130 : ¬ v 130 := u3x1 h.g8.c1134 (neg2 b178) b11
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b150 : ¬ v 150 := u3x1 h.g10.c1401 (neg2 b209) b6
  have b155 : ¬ v 155 := u3x1 h.g10.c1402 (neg2 b209) b8
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b239 : ¬ v 239 := u3x0 h.g11.c1693 (neg2 b54) b17
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b241 : v 241 := u5x4 h.g11.c1674 (neg2 b84) b238 b239 b240
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b20 : v 20 := u3x2 h.g11.c1710 (neg2 b241) (neg2 b165)
  have b27 : v 27 := u3x2 h.g12.c1747 (neg2 b245) (neg2 b165)
  exact u4x4 h.g2.c250 (neg2 b19) (neg2 b20) (neg2 b26) (neg2 b27)

theorem d2518 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 209 ∨ ¬ v 205 ∨ ¬ v 2 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b205 : v 205 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b14 : v 14 := u3x2 h.g10.c1404 (neg2 b209) (neg2 b170)
  have b13 : v 13 := u3x2 h.g10.c1367 (neg2 b205) (neg2 b170)
  exact u4x4 h.g0.c11 (neg2 b2) (neg2 b13) (neg2 b4) (neg2 b14)

theorem d2519 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 248 ∨ v 200 ∨ ¬ v 205 ∨ v 33 ∨ ¬ v 86 ∨ v 246 ∨ v 198 ∨ ¬ v 2 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inl z))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b205 : v 205 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b170 : ¬ v 170 := u5x0 (d2518 v h) (neg2 b209) (neg2 b205) (neg2 b2) (neg2 b4)
  have b249 : ¬ v 249 := u2x0 h.g12.c1778 b170
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b56 : ¬ v 56 := u3x1 h.g12.c1769 (neg2 b247) b33
  have b199 : ¬ v 199 := u2x0 h.g9.c1301 b56
  have b201 : v 201 := u4x3 h.g9.c1286 b198 b199 b200
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b9 : v 9 := u3x2 h.g10.c1366 (neg2 b205) (neg2 b160)
  have b10 : v 10 := u3x2 h.g10.c1403 (neg2 b209) (neg2 b160)
  exact u4x4 h.g0.c9 (neg2 b2) (neg2 b9) (neg2 b4) (neg2 b10)

theorem d2520 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 105 ∨ ¬ v 107 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b165 : v 165 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u4x0 (d2515 v h) (neg2 b75) (neg2 b2) (neg2 b4)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b204 : ¬ v 204 := u3x0 h.g10.c1355 (neg2 b105) b1
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b95 : ¬ v 95 := u5x0 (d2504 v h) (neg2 b2) (neg2 b75) (neg2 b4) (neg2 b76)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d2375 v h) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b51 : ¬ v 51 := u3x1 h.g5.c662 (neg2 b107) b1
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b52 : ¬ v 52 := u2x1 h.g4.c661 (neg2 b107)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b73 : v 73 := u2x1 h.g4.c660 (neg2 b107)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b74 : v 74 := u2x1 h.g7.c1043 (neg2 b167)
  have b57 : ¬ v 57 := u2x1 h.g7.c1044 (neg2 b167)
  have b41 : v 41 := u3x2 h.g7.c1050 (neg2 b167) (neg2 b73)
  have b43 : v 43 := u3x2 h.g5.c667 (neg2 b107) (neg2 b74)
  have b203 : ¬ v 203 := u2x0 h.g9.c1346 b57
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b44 : ¬ v 44 := u4x3 h.g1.c211 (neg2 b3) (neg2 b4) (neg2 b43)
  have b205 : v 205 := u5x4 h.g9.c1331 (neg2 b75) b202 b203 b204
  have b112 : ¬ v 112 := u3x0 h.g5.c698 (neg2 b74) b44
  have b140 : ¬ v 140 := u3x1 h.g10.c1362 (neg2 b205) b1
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b187 : ¬ v 187 := u4x3 h.g13.c1879 (neg2 b61) (neg2 b91) (neg2 b178)
  have b29 : ¬ v 29 := u17x0 (d2517 v h) (neg2 b178) b112 b207 (neg2 b41) (neg2 b165) (neg2 b105) (neg2 b24) (neg2 b18) (neg2 b32) (neg2 b85) (neg2 b31) (neg2 b84) (neg2 b107) (neg2 b3) (neg2 b2) (neg2 b4)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b209 : ¬ v 209 := u10x0 (d2519 v h) b248 b200 (neg2 b205) b33 (neg2 b86) b246 b198 (neg2 b2) (neg2 b4)
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b130 : v 130 := u2x1 h.g10.c1391 (neg2 b208)
  have b11 : v 11 := u3x2 h.g8.c1134 (neg2 b178) (neg2 b130)
  have b12 : ¬ v 12 := u4x3 h.g0.c10 (neg2 b2) (neg2 b11) (neg2 b4)
  have b189 : ¬ v 189 := u3x0 h.g8.c1186 (neg2 b165) b12
  have b188 : ¬ v 188 := u3x0 h.g8.c1179 (neg2 b130) b12
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d2521 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 105 ∨ ¬ v 107 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b73 : v 73 := u2x1 h.g4.c660 (neg2 b107)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b165 : ¬ v 165 := u6x0 (d2520 v h) (neg2 b105) (neg2 b107) (neg2 b75) (neg2 b2) (neg2 b4)
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b95 : ¬ v 95 := u5x0 (d2504 v h) (neg2 b2) (neg2 b75) (neg2 b4) (neg2 b76)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b3 : v 3 := u4x0 (d2515 v h) (neg2 b75) (neg2 b2) (neg2 b4)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b204 : ¬ v 204 := u3x0 h.g10.c1355 (neg2 b105) b1
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  have b203 : v 203 := u5x2 h.g9.c1331 (neg2 b75) b202 b204 b205
  have b57 : v 57 := u2x1 h.g9.c1346 (neg2 b203)
  have b132 : ¬ v 132 := u2x0 h.g6.c816 (neg2 b57)
  have b130 : ¬ v 130 := u3x1 (d2463 v h) b134 b132
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b200 : ¬ v 200 := u3x0 h.g9.c1310 (neg2 b105) b29
  have b248 : ¬ v 248 := u3x0 h.g12.c1772 (neg2 b105) b29
  have b160 : ¬ v 160 := u12x1 (d2503 v h) (neg2 b84) (neg2 b203) (neg2 b100) (neg2 b2) b246 b206 b248 (neg2 b4) (neg2 b104) (neg2 b76) b209
  have b8 : v 8 := u17x1 (d2505 v h) (neg2 b207) (neg2 b100) (neg2 b84) (neg2 b2) (neg2 b75) b246 b206 b202 b198 b194 b248 b200 (neg2 b4) (neg2 b104) (neg2 b76) b165
  have b201 : ¬ v 201 := u2x0 h.g9.c1316 b160
  have b10 : ¬ v 10 := u4x1 h.g1.c142 (neg2 b8) (neg2 b18) (neg2 b19)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b56 : ¬ v 56 := u3x1 h.g10.c1389 (neg2 b207) b10
  exact u2x2 h.g9.c1301 (neg2 b199) b56

theorem d2522 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 107 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b95 : ¬ v 95 := u5x0 (d2504 v h) (neg2 b2) (neg2 b75) (neg2 b4) (neg2 b76)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d2375 v h) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)
  have b159 : ¬ v 159 := u2x0 h.g7.c996 b88
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b24 : v 24 := u3x2 h.g4.c558 (neg2 b96) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b31 : v 31 := u3x2 h.g4.c559 (neg2 b96) (neg2 b86)
  have b154 : ¬ v 154 := u3x1 (d2236 v h) (neg2 b96) (neg2 b104)
  have b73 : v 73 := u2x1 h.g4.c660 (neg2 b107)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b3 : v 3 := u4x0 (d2515 v h) (neg2 b75) (neg2 b2) (neg2 b4)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b204 : ¬ v 204 := u3x0 h.g10.c1355 (neg2 b105) b1
  have b165 : ¬ v 165 := u6x0 (d2520 v h) (neg2 b105) (neg2 b107) (neg2 b75) (neg2 b2) (neg2 b4)
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b203 : v 203 := u5x2 h.g9.c1331 (neg2 b75) b202 b204 b205
  have b57 : v 57 := u2x1 h.g9.c1346 (neg2 b203)
  have b132 : ¬ v 132 := u2x0 h.g6.c816 (neg2 b57)
  have b130 : ¬ v 130 := u3x1 (d2463 v h) b134 b132
  have b208 : ¬ v 208 := u2x0 h.g10.c1391 b130
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b29 : v 29 := u6x0 (d2521 v h) (neg2 b105) (neg2 b107) (neg2 b75) (neg2 b2) (neg2 b4)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b6 : ¬ v 6 := u4x1 h.g1.c170 (neg2 b3) (neg2 b29) (neg2 b31)
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b192 : ¬ v 192 := u3x0 h.g8.c1220 (neg2 b105) b15
  have b196 : ¬ v 196 := u3x0 h.g9.c1265 (neg2 b105) b22
  have b153 : ¬ v 153 := u3x0 h.g6.c960 (neg2 b76) b6
  have b54 : ¬ v 54 := u3x1 h.g10.c1387 (neg2 b207) b6
  have b158 : ¬ v 158 := u3x0 h.g7.c991 (neg2 b76) b8
  have b55 : ¬ v 55 := u3x1 h.g10.c1388 (neg2 b207) b8
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b157 : v 157 := u4x3 (d2468 v h) b158 (neg2 b155) b159
  have b38 : v 38 := u3x2 h.g6.c957 (neg2 b152) (neg2 b73)
  have b39 : v 39 := u3x2 h.g7.c988 (neg2 b157) (neg2 b73)
  exact u4x4 h.g3.c390 (neg2 b31) (neg2 b32) (neg2 b38) (neg2 b39)

theorem d2523 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u4x0 (d2515 v h) (neg2 b75) (neg2 b2) (neg2 b4)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b73 : v 73 := u2x1 h.g4.c660 (neg2 b107)
  have b52 : ¬ v 52 := u2x1 h.g4.c661 (neg2 b107)
  have b90 : ¬ v 90 := u2x1 (d2333 v h) (neg2 b107)
  have b51 : ¬ v 51 := u3x1 h.g5.c662 (neg2 b107) b1
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b177 : ¬ v 177 := u2x0 h.g8.c1121 b52
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b60 : ¬ v 60 := u2x0 h.g3.c460 b51
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b95 : ¬ v 95 := u5x0 (d2504 v h) (neg2 b2) (neg2 b75) (neg2 b4) (neg2 b76)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b99 : ¬ v 99 := u2x1 h.g13.c2094 (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d2375 v h) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b149 : ¬ v 149 := u2x0 h.g6.c934 b88
  have b105 : ¬ v 105 := u5x0 (d2522 v h) (neg2 b107) (neg2 b75) (neg2 b2) (neg2 b4)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : v 140 := u2x1 h.g8.c1136 (neg2 b179)
  have b188 : ¬ v 188 := u4x3 h.g13.c1881 (neg2 b61) (neg2 b91) (neg2 b179)
  have b187 : ¬ v 187 := u4x3 h.g13.c1880 (neg2 b61) (neg2 b91) (neg2 b179)
  have b142 : v 142 := u4x3 (d2465 v h) (neg2 b140) b143 b144
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b74 : v 74 := u2x1 h.g6.c888 (neg2 b142)
  have b36 : v 36 := u3x2 h.g6.c895 (neg2 b142) (neg2 b73)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b43 : v 43 := u3x2 h.g5.c667 (neg2 b107) (neg2 b74)
  have b37 : ¬ v 37 := u4x3 h.g1.c190 (neg2 b3) (neg2 b4) (neg2 b36)
  have b44 : ¬ v 44 := u4x3 h.g1.c211 (neg2 b3) (neg2 b4) (neg2 b43)
  have b147 : ¬ v 147 := u3x0 h.g6.c926 (neg2 b73) b37
  have b81 : ¬ v 81 := u3x1 h.g4.c514 (neg2 b91) b44
  have b148 : v 148 := u4x0 (d2466 v h) (neg2 b145) b149 b147
  exact u2x2 h.g6.c927 (neg2 b148) b81

theorem d2525 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 203 ∨ v 134 ∨ v 169 ∨ v 202 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inl z))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b132 : ¬ v 132 := u2x0 h.g6.c816 (neg2 b57)
  have b167 : ¬ v 167 := u2x0 h.g7.c1044 (neg2 b57)
  have b130 : ¬ v 130 := u3x1 (d2463 v h) b134 b132
  have b165 : ¬ v 165 := u3x1 (d2470 v h) b169 b167
  have b204 : ¬ v 204 := u2x0 h.g10.c1354 b130
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  exact u5x5 h.g9.c1331 (neg2 b75) b202 b203 b204 b205

theorem d2531 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 52 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 100 ∨ ¬ v 104 ∨ v 194 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b195 : v 195 := u5x3 (d2436 v h) (neg2 b100) (neg2 b199) (neg2 b104) b194
  have b29 : v 29 := u3x2 h.g9.c1303 (neg2 b199) (neg2 b52)
  have b22 : v 22 := u3x2 h.g9.c1258 (neg2 b195) (neg2 b52)
  exact u4x4 h.g2.c317 (neg2 b22) (neg2 b24) (neg2 b29) (neg2 b31)

theorem d2533 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 193 ∨ ¬ v 4 ∨ v 197 ∨ ¬ v 125 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 100 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b95 : ¬ v 95 := u5x0 (d2504 v h) (neg2 b2) (neg2 b75) (neg2 b4) (neg2 b76)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d2375 v h) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b124 : ¬ v 124 := u3x0 h.g5.c772 (neg2 b85) b25
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b8 : ¬ v 8 := u4x0 h.g1.c142 (neg2 b10) (neg2 b18) (neg2 b19)
  have b9 : ¬ v 9 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b10)
  have b22 : ¬ v 22 := u4x2 h.g1.c151 (neg2 b3) (neg2 b10) (neg2 b26)
  have b15 : ¬ v 15 := u4x2 h.g1.c130 (neg2 b3) (neg2 b10) (neg2 b19)
  have b6 : ¬ v 6 := u4x0 h.g1.c160 (neg2 b10) (neg2 b24) (neg2 b26)
  have b123 : ¬ v 123 := u3x0 h.g5.c763 (neg2 b76) b8
  have b204 : ¬ v 204 := u3x0 h.g10.c1359 (neg2 b125) b9
  have b195 : ¬ v 195 := u3x0 h.g9.c1258 (neg2 b52) b22
  have b191 : ¬ v 191 := u3x0 h.g8.c1213 (neg2 b52) b15
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b205 : v 205 := u5x4 h.g9.c1331 (neg2 b75) b202 b203 b204
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b165 : v 165 := u2x1 h.g10.c1361 (neg2 b205)
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b122 : v 122 := u4x3 (d2461 v h) b124 (neg2 b120) b123
  have b117 : v 117 := u4x2 (d2460 v h) b119 b118 (neg2 b115)
  have b74 : v 74 := u2x1 h.g7.c1043 (neg2 b167)
  have b46 : v 46 := u3x2 h.g5.c760 (neg2 b122) (neg2 b74)
  have b45 : v 45 := u3x2 h.g5.c729 (neg2 b117) (neg2 b74)
  exact u4x4 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b45) (neg2 b46)

theorem d2535 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 209 ∨ ¬ v 177 ∨ ¬ v 18 ∨ v 203 ∨ ¬ v 4 ∨ ¬ v 32 ∨ v 60 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b249 : v 249 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b177 : v 177 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b95 : ¬ v 95 := u5x0 (d2504 v h) (neg2 b2) (neg2 b75) (neg2 b4) (neg2 b76)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b238 : ¬ v 238 := u2x0 h.g11.c1681 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b34 : v 34 := u3x2 h.g12.c1784 (neg2 b249) (neg2 b165)
  have b14 : v 14 := u3x2 h.g10.c1404 (neg2 b209) (neg2 b170)
  have b205 : ¬ v 205 := u5x2 (d2518 v h) (neg2 b170) (neg2 b209) (neg2 b2) (neg2 b4)
  have b20 : ¬ v 20 := u4x1 h.g2.c269 (neg2 b18) (neg2 b32) (neg2 b34)
  have b13 : ¬ v 13 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b14)
  have b204 : v 204 := u5x3 h.g9.c1331 (neg2 b75) b202 b203 b205
  have b241 : ¬ v 241 := u3x0 h.g11.c1710 (neg2 b165) b20
  have b58 : ¬ v 58 := u3x1 h.g8.c1128 (neg2 b177) b13
  have b135 : ¬ v 135 := u3x1 h.g10.c1360 (neg2 b204) b13
  have b239 : ¬ v 239 := u2x0 h.g11.c1689 b58
  have b240 : ¬ v 240 := u2x0 h.g11.c1697 b135
  exact u5x5 h.g11.c1674 (neg2 b84) b238 b239 b240 b241

theorem d2536 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 200 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 100 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b248 : ¬ v 248 := u3x0 h.g12.c1776 (neg2 b125) b33
  have b197 : ¬ v 197 := u4x2 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b200)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b142 : ¬ v 142 := u2x0 h.g6.c889 (neg2 b52)
  have b107 : ¬ v 107 := u2x0 h.g4.c661 (neg2 b52)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b95 : ¬ v 95 := u5x0 (d2504 v h) (neg2 b2) (neg2 b75) (neg2 b4) (neg2 b76)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b193 : ¬ v 193 := u4x2 h.g13.c2130 (neg2 b96) (neg2 b104) (neg2 b200)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b134 : ¬ v 134 := u5x0 (d2326 v h) (neg2 b26) (neg2 b85) (neg2 b19) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d2375 v h) (neg2 b19) (neg2 b18) (neg2 b104) (neg2 b100)
  have b17 : ¬ v 17 := u4x0 h.g2.c244 (neg2 b19) (neg2 b24) (neg2 b26)
  have b109 : ¬ v 109 := u5x0 (d2514 v h) (neg2 b18) (neg2 b32) (neg2 b84) (neg2 b86)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b169 : ¬ v 169 := u2x0 h.g7.c1059 b88
  have b119 : ¬ v 119 := u3x0 h.g5.c740 (neg2 b84) b17
  have b105 : ¬ v 105 := u4x2 (d2458 v h) b109 b108 b107
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b57 : ¬ v 57 := u6x0 (d2525 v h) b203 b134 b169 b202 (neg2 b75)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  have b177 : v 177 := u4x1 h.g7.c1106 b176 b178 b179
  have b10 : ¬ v 10 := u10x0 (d2533 v h) b193 (neg2 b4) b197 (neg2 b125) (neg2 b24) (neg2 b31) (neg2 b100) (neg2 b52) (neg2 b73)
  have b128 : ¬ v 128 := u3x0 h.g5.c794 (neg2 b76) b10
  have b208 : ¬ v 208 := u3x0 h.g10.c1396 (neg2 b125) b10
  have b127 : v 127 := u4x0 (d2462 v h) b128 (neg2 b125) b129
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b165 : v 165 := u2x1 h.g10.c1398 (neg2 b209)
  have b167 : v 167 := u3x2 (d2470 v h) b169 (neg2 b165)
  have b74 : v 74 := u2x1 h.g7.c1043 (neg2 b167)
  have b47 : v 47 := u3x2 h.g5.c791 (neg2 b127) (neg2 b74)
  have b45 : ¬ v 45 := u4x2 h.g3.c370 (neg2 b24) (neg2 b26) (neg2 b47)
  have b117 : ¬ v 117 := u3x0 h.g5.c729 (neg2 b74) b45
  have b249 : ¬ v 249 := u9x0 (d2535 v h) (neg2 b209) (neg2 b177) (neg2 b18) b203 (neg2 b4) (neg2 b32) b60 (neg2 b73)
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b29 : v 29 := u3x2 h.g12.c1765 (neg2 b247) (neg2 b52)
  have b15 : ¬ v 15 := u4x0 h.g2.c255 (neg2 b18) (neg2 b29) (neg2 b32)
  have b6 : ¬ v 6 := u4x1 h.g1.c170 (neg2 b3) (neg2 b29) (neg2 b31)
  have b191 : ¬ v 191 := u3x0 h.g8.c1213 (neg2 b52) b15
  have b118 : ¬ v 118 := u3x0 h.g5.c732 (neg2 b76) b6
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b115 : ¬ v 115 := u4x3 (d2460 v h) b119 b118 b117
  exact u2x2 h.g8.c1219 (neg2 b192) b115

theorem d2537 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ v 197 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 100 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b29 : v 29 := u3x2 h.g12.c1765 (neg2 b247) (neg2 b52)
  have b172 : ¬ v 172 := u2x0 h.g7.c1076 (neg2 b58)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b243 : ¬ v 243 := u3x0 h.g12.c1728 (neg2 b52) b22
  have b195 : ¬ v 195 := u3x0 h.g9.c1258 (neg2 b52) b22
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b244 : ¬ v 244 := u3x0 h.g12.c1738 (neg2 b120) b25
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b14 : v 14 := u3x2 h.g7.c1085 (neg2 b173) (neg2 b76)
  have b43 : v 43 := u3x2 h.g4.c474 (neg2 b61) (neg2 b81)
  have b49 : ¬ v 49 := u4x3 h.g2.c216 (neg2 b3) (neg2 b14) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b32) (neg2 b43)
  have b227 : ¬ v 227 := u3x0 h.g11.c1576 (neg2 b58) b49
  have b228 : ¬ v 228 := u3x0 h.g11.c1581 (neg2 b120) b46
  exact u4x4 (d2473 v h) b227 b228 b226 (neg2 b81)

theorem d2538 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 249 ∨ v 4 ∨ v 197 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 100 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b249 : v 249 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b22 : ¬ v 22 := u4x0 h.g2.c317 (neg2 b24) (neg2 b29) (neg2 b31)
  have b6 : ¬ v 6 := u4x1 h.g1.c170 (neg2 b3) (neg2 b29) (neg2 b31)
  have b8 : ¬ v 8 := u4x1 h.g1.c171 (neg2 b3) (neg2 b29) (neg2 b32)
  have b243 : ¬ v 243 := u3x0 h.g12.c1728 (neg2 b52) b22
  have b195 : ¬ v 195 := u3x0 h.g9.c1258 (neg2 b52) b22
  have b95 : ¬ v 95 := u3x0 h.g4.c550 (neg2 b76) b6
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b188 : ¬ v 188 := u3x0 h.g8.c1177 (neg2 b120) b8
  have b208 : ¬ v 208 := u3x0 h.g10.c1395 (neg2 b120) b8
  have b244 : ¬ v 244 := u3x0 h.g12.c1738 (neg2 b120) b25
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b165 : ¬ v 165 := u5x0 (d2490 v h) (neg2 b249) (neg2 b245) (neg2 b31) (neg2 b24)
  have b145 : ¬ v 145 := u4x0 (d2495 v h) (neg2 b249) (neg2 b245) (neg2 b96)
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b207 : v 207 := u5x2 h.g10.c1368 (neg2 b76) b206 b208 b209
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b53 : ¬ v 53 := u3x1 h.g10.c1386 (neg2 b207) b4
  exact u2x2 h.g8.c1166 (neg2 b187) b53

theorem d2539 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 187 ∨ ¬ v 245 ∨ ¬ v 120 ∨ ¬ v 249 ∨ ¬ v 125 ∨ ¬ v 100 ∨ ¬ v 104 ∨ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b245 : v 245 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b249 : v 249 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b145 : ¬ v 145 := u4x0 (d2495 v h) (neg2 b249) (neg2 b245) (neg2 b96)
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b10 : v 10 := u3x2 h.g8.c1178 (neg2 b188) (neg2 b125)
  have b8 : v 8 := u3x2 h.g8.c1177 (neg2 b188) (neg2 b120)
  exact u4x4 h.g1.c142 (neg2 b8) (neg2 b10) (neg2 b18) (neg2 b19)

theorem d2540 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 205 ∨ ¬ v 125 ∨ ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 52 ∨ v 202 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inl z))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b9 : ¬ v 9 := u4x1 h.g0.c55 (neg2 b5) (neg2 b24) (neg2 b26)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b204 : ¬ v 204 := u3x0 h.g10.c1359 (neg2 b125) b9
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  exact u5x5 h.g9.c1331 (neg2 b75) b202 b203 b204 b205

theorem d2541 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 120 ∨ ¬ v 249 ∨ v 4 ∨ ¬ v 125 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 100 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b245 : v 245 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b249 : v 249 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b165 : ¬ v 165 := u5x0 (d2490 v h) (neg2 b249) (neg2 b245) (neg2 b31) (neg2 b24)
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  have b209 : ¬ v 209 := u2x0 h.g10.c1398 b165
  have b95 : ¬ v 95 := u7x0 (d2540 v h) b205 (neg2 b125) (neg2 b24) (neg2 b26) (neg2 b52) b202
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b187 : v 187 := u9x1 (d2539 v h) (neg2 b96) (neg2 b245) (neg2 b120) (neg2 b249) (neg2 b125) (neg2 b100) (neg2 b104) b186
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b18 : v 18 := u3x2 h.g4.c598 (neg2 b100) (neg2 b84)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b10 : v 10 := u3x2 h.g10.c1396 (neg2 b208) (neg2 b125)
  have b8 : v 8 := u3x2 h.g10.c1395 (neg2 b208) (neg2 b120)
  exact u4x4 h.g1.c142 (neg2 b8) (neg2 b10) (neg2 b18) (neg2 b19)

theorem d2542 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 170 ∨ ¬ v 125 ∨ ¬ v 26 ∨ ¬ v 52 ∨ v 226 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b58 : v 58 := u2x1 h.g12.c1726 (neg2 b243)
  have b22 : v 22 := u3x2 h.g12.c1728 (neg2 b243) (neg2 b52)
  have b172 : ¬ v 172 := u2x0 h.g7.c1076 (neg2 b58)
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b81 : v 81 := u2x1 h.g7.c1083 (neg2 b173)
  have b14 : v 14 := u3x2 h.g7.c1085 (neg2 b173) (neg2 b76)
  have b43 : v 43 := u3x2 h.g4.c474 (neg2 b61) (neg2 b81)
  have b47 : ¬ v 47 := u4x3 h.g3.c361 (neg2 b22) (neg2 b26) (neg2 b43)
  have b49 : ¬ v 49 := u4x3 h.g2.c216 (neg2 b3) (neg2 b14) (neg2 b43)
  have b228 : ¬ v 228 := u3x0 h.g11.c1582 (neg2 b125) b47
  have b227 : ¬ v 227 := u3x0 h.g11.c1576 (neg2 b58) b49
  exact u4x4 (d2473 v h) b227 b228 b226 (neg2 b81)

theorem d2543 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ v 4 ∨ v 197 ∨ ¬ v 125 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 100 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b245 : v 245 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b248 : ¬ v 248 := u3x0 h.g12.c1776 (neg2 b125) b33
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b247 : ¬ v 247 := u7x0 (d2537 v h) b197 (neg2 b24) (neg2 b31) (neg2 b100) (neg2 b52) (neg2 b73)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b165 : ¬ v 165 := u5x0 (d2490 v h) (neg2 b249) (neg2 b245) (neg2 b31) (neg2 b24)
  have b120 : ¬ v 120 := u10x1 (d2541 v h) (neg2 b245) (neg2 b249) b4 (neg2 b125) (neg2 b24) (neg2 b31) (neg2 b100) (neg2 b52) (neg2 b73)
  have b205 : ¬ v 205 := u2x0 h.g10.c1361 b165
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b95 : ¬ v 95 := u7x0 (d2540 v h) b205 (neg2 b125) (neg2 b24) (neg2 b26) (neg2 b52) b202
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b193 : ¬ v 193 := u4x2 h.g13.c2099 (neg2 b96) (neg2 b100) (neg2 b195)
  have b192 : ¬ v 192 := u4x2 h.g13.c2098 (neg2 b96) (neg2 b100) (neg2 b195)
  have b22 : v 22 := u3x2 h.g9.c1258 (neg2 b195) (neg2 b52)
  have b84 : v 84 := u2x1 h.g4.c555 (neg2 b96)
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b19 : v 19 := u3x2 h.g4.c638 (neg2 b104) (neg2 b84)
  have b15 : v 15 := u3x2 h.g8.c1213 (neg2 b191) (neg2 b52)
  exact u4x4 h.g2.c235 (neg2 b15) (neg2 b19) (neg2 b22) (neg2 b26)

theorem d2544 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 100 ∨ v 201 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b226 : ¬ v 226 := u2x0 h.g11.c1561 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b25 : ¬ v 25 := u4x1 h.g2.c327 (neg2 b24) (neg2 b31) (neg2 b32)
  have b33 : ¬ v 33 := u4x3 h.g2.c328 (neg2 b24) (neg2 b26) (neg2 b31)
  have b199 : ¬ v 199 := u7x0 (d2531 v h) (neg2 b52) (neg2 b24) (neg2 b31) (neg2 b100) (neg2 b104) b194
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b197 : ¬ v 197 := u4x2 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b200)
  have b248 : ¬ v 248 := u3x0 h.g12.c1776 (neg2 b125) b33
  have b4 : ¬ v 4 := u7x0 (d2536 v h) (neg2 b200) (neg2 b24) (neg2 b31) (neg2 b100) (neg2 b52) (neg2 b73)
  have b247 : ¬ v 247 := u7x0 (d2537 v h) b197 (neg2 b24) (neg2 b31) (neg2 b100) (neg2 b52) (neg2 b73)
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b29 : ¬ v 29 := u9x0 (d2538 v h) (neg2 b249) b4 b197 (neg2 b24) (neg2 b31) (neg2 b100) (neg2 b52) (neg2 b73)
  have b105 : ¬ v 105 := u3x1 h.g9.c1310 (neg2 b200) b29
  have b140 : ¬ v 140 := u3x1 h.g12.c1779 (neg2 b249) b29
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b177 : v 177 := u4x1 h.g7.c1106 b176 b178 b179
  have b243 : ¬ v 243 := u6x0 (d2542 v h) (neg2 b170) (neg2 b125) (neg2 b26) (neg2 b52) b226
  have b245 : ¬ v 245 := u9x0 (d2543 v h) b4 b197 (neg2 b125) (neg2 b24) (neg2 b31) (neg2 b100) (neg2 b52) (neg2 b73)
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b120 : ¬ v 120 := u3x1 h.g12.c1738 (neg2 b244) b25
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b22 : v 22 := u3x2 h.g9.c1258 (neg2 b195) (neg2 b52)
  have b7 : v 7 := u3x2 h.g8.c1125 (neg2 b177) (neg2 b55)
  have b6 : ¬ v 6 := u4x1 h.g1.c149 (neg2 b3) (neg2 b22) (neg2 b24)
  have b5 : ¬ v 5 := u4x0 h.g0.c75 (neg2 b7) (neg2 b31) (neg2 b32)
  have b95 : ¬ v 95 := u3x0 h.g4.c550 (neg2 b76) b6
  have b54 : ¬ v 54 := u3x1 h.g8.c1124 (neg2 b177) b5
  have b96 : v 96 := u3x1 (d2455 v h) b95 b94
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b193 : ¬ v 193 := u4x2 h.g13.c2130 (neg2 b96) (neg2 b104) (neg2 b200)
  have b192 : ¬ v 192 := u4x2 h.g13.c2098 (neg2 b96) (neg2 b100) (neg2 b195)
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d2545 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 205 ∨ v 208 ∨ ¬ v 177 ∨ ¬ v 95 ∨ ¬ v 31 ∨ v 60 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b249 : v 249 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b205 : v 205 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b177 : v 177 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b165 : v 165 := u2x1 h.g10.c1361 (neg2 b205)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b34 : v 34 := u3x2 h.g12.c1784 (neg2 b249) (neg2 b165)
  have b13 : v 13 := u3x2 h.g10.c1367 (neg2 b205) (neg2 b170)
  have b11 : ¬ v 11 := u4x1 h.g0.c77 (neg2 b5) (neg2 b31) (neg2 b34)
  have b14 : ¬ v 14 := u5x3 (d2175 v h) (neg2 b95) (neg2 b13) (neg2 b75) (neg2 b76)
  have b57 : ¬ v 57 := u3x1 h.g8.c1127 (neg2 b177) b11
  have b209 : ¬ v 209 := u3x0 h.g10.c1404 (neg2 b170) b14
  have b207 : ¬ v 207 := u2x0 h.g10.c1383 b57
  exact u5x5 h.g10.c1368 (neg2 b76) b206 b207 b208 b209

theorem d2546 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 100 ∨ v 201 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b142 : ¬ v 142 := u2x0 h.g6.c889 (neg2 b52)
  have b107 : ¬ v 107 := u2x0 h.g4.c661 (neg2 b52)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b24 : ¬ v 24 := u6x0 (d2544 v h) (neg2 b31) (neg2 b100) b201 (neg2 b52) (neg2 b73)
  have b96 : ¬ v 96 := u3x0 h.g4.c558 (neg2 b85) b24
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b29 : ¬ v 29 := u4x2 h.g1.c170 (neg2 b3) (neg2 b6) (neg2 b31)
  have b8 : ¬ v 8 := u4x1 h.g1.c180 (neg2 b6) (neg2 b31) (neg2 b32)
  have b7 : ¬ v 7 := u4x1 h.g0.c75 (neg2 b5) (neg2 b31) (neg2 b32)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b247 : ¬ v 247 := u3x0 h.g12.c1765 (neg2 b52) b29
  have b199 : ¬ v 199 := u3x0 h.g9.c1303 (neg2 b52) b29
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b105 : ¬ v 105 := u4x2 (d2458 v h) b109 b108 b107
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b197 : ¬ v 197 := u4x2 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b200)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b177 : v 177 := u4x1 h.g7.c1106 b176 b178 b179
  have b55 : ¬ v 55 := u3x1 h.g8.c1125 (neg2 b177) b7
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b208 : ¬ v 208 := u3x0 h.g10.c1395 (neg2 b120) b8
  have b204 : ¬ v 204 := u3x0 h.g10.c1358 (neg2 b120) b7
  have b205 : v 205 := u5x4 h.g9.c1331 (neg2 b75) b202 b203 b204
  have b249 : ¬ v 249 := u8x0 (d2545 v h) (neg2 b205) b208 (neg2 b177) (neg2 b95) (neg2 b31) b60 b206
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b33 : v 33 := u3x2 h.g12.c1776 (neg2 b248) (neg2 b125)
  have b35 : v 35 := u3x2 h.g9.c1315 (neg2 b200) (neg2 b135)
  have b28 : v 28 := u3x2 h.g9.c1270 (neg2 b196) (neg2 b135)
  exact u4x4 h.g3.c335 (neg2 b26) (neg2 b28) (neg2 b33) (neg2 b35)

theorem d2547 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 196 ∨ ¬ v 200 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b135 : v 135 := u2x1 h.g12.c1771 (neg2 b248)
  have b33 : v 33 := u3x2 h.g12.c1776 (neg2 b248) (neg2 b125)
  have b35 : v 35 := u3x2 h.g9.c1315 (neg2 b200) (neg2 b135)
  have b28 : v 28 := u3x2 h.g9.c1270 (neg2 b196) (neg2 b135)
  exact u4x4 h.g3.c335 (neg2 b26) (neg2 b28) (neg2 b33) (neg2 b35)

theorem d2548 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ v 192 ∨ ¬ v 177 ∨ ¬ v 120 ∨ v 31 ∨ ¬ v 32 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b177 : v 177 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b96 : ¬ v 96 := u3x0 h.g4.c559 (neg2 b86) b31
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b58 : v 58 := u2x1 h.g12.c1763 (neg2 b247)
  have b29 : v 29 := u3x2 h.g12.c1765 (neg2 b247) (neg2 b52)
  have b54 : ¬ v 54 := u3x1 h.g12.c1767 (neg2 b247) b31
  have b13 : v 13 := u3x2 h.g8.c1128 (neg2 b177) (neg2 b58)
  have b18 : ¬ v 18 := u4x1 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  have b191 : ¬ v 191 := u2x0 h.g8.c1211 b54
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b2) (neg2 b13) (neg2 b16)
  have b212 : ¬ v 212 := u3x0 h.g10.c1432 (neg2 b120) b18
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b211 : ¬ v 211 := u3x0 h.g10.c1427 (neg2 b58) b21
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  exact u3x3 h.g10.c1438 (neg2 b213) (neg2 b150) b17

theorem d2549 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 123 ∨ ¬ v 177 ∨ ¬ v 120 ∨ v 249 ∨ v 31 ∨ ¬ v 100 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b200 : v 200 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b177 : v 177 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b197 : ¬ v 197 := u4x2 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b200)
  have b115 : ¬ v 115 := u3x1 h.g9.c1312 (neg2 b200) b31
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b247 : ¬ v 247 := u8x0 (d2548 v h) b192 (neg2 b177) (neg2 b120) b31 (neg2 b32) (neg2 b52) (neg2 b73)
  have b248 : v 248 := u5x3 h.g12.c1748 (neg2 b86) b246 b247 b249
  have b33 : v 33 := u3x2 h.g12.c1776 (neg2 b248) (neg2 b125)
  have b196 : ¬ v 196 := u4x1 (d2547 v h) (neg2 b248) (neg2 b200) (neg2 b26)
  have b25 : ¬ v 25 := u4x0 h.g3.c331 (neg2 b26) (neg2 b32) (neg2 b33)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b124 : ¬ v 124 := u3x0 h.g5.c772 (neg2 b85) b25
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b122 : v 122 := u4x3 (d2461 v h) b124 (neg2 b120) b123
  exact u2x2 h.g5.c754 (neg2 b122) (neg2 b55)

theorem d2550 (v : Nat → Prop) (h : Inputs v) : v 123 ∨ ¬ v 177 ∨ ¬ v 120 ∨ v 249 ∨ ¬ v 100 ∨ v 201 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b123 : ¬ v 123 := fun z => rejected (Or.inl z)
  have b177 : v 177 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b31 : ¬ v 31 := u5x0 (d2546 v h) (neg2 b100) b201 (neg2 b52) (neg2 b73)
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b200 : ¬ v 200 := u9x0 (d2549 v h) b123 (neg2 b177) (neg2 b120) b249 b31 (neg2 b100) (neg2 b52) (neg2 b73)
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b195 : v 195 := u5x3 (d2436 v h) (neg2 b100) (neg2 b199) (neg2 b104) b194
  have b29 : v 29 := u3x2 h.g9.c1303 (neg2 b199) (neg2 b52)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b22 : v 22 := u3x2 h.g9.c1258 (neg2 b195) (neg2 b52)
  have b122 : ¬ v 122 := u2x0 h.g5.c754 (neg2 b55)
  have b25 : ¬ v 25 := u4x1 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b124 : v 124 := u4x0 (d2461 v h) (neg2 b120) b123 b122
  exact u3x3 h.g5.c772 (neg2 b124) (neg2 b85) b25

theorem d2551 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 95 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b123 : v 123 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr z))
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b7 : v 7 := u3x2 h.g5.c762 (neg2 b123) (neg2 b75)
  have b8 : v 8 := u3x2 h.g5.c763 (neg2 b123) (neg2 b76)
  exact u4x4 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d2552 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 177 ∨ ¬ v 120 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 32 ∨ ¬ v 52 ∨ v 176 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inl z))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b143 : ¬ v 143 := u3x0 h.g6.c897 (neg2 b75) b1
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b142 : ¬ v 142 := u2x0 h.g6.c889 (neg2 b52)
  have b29 : ¬ v 29 := u4x2 h.g1.c171 (neg2 b3) (neg2 b8) (neg2 b32)
  have b7 : ¬ v 7 := u4x1 h.g0.c12 (neg2 b5) (neg2 b6) (neg2 b8)
  have b144 : ¬ v 144 := u3x0 h.g6.c908 (neg2 b86) b29
  have b178 : ¬ v 178 := u3x0 h.g8.c1132 (neg2 b120) b7
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  exact u2x2 h.g8.c1136 (neg2 b179) b140

theorem d2553 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 177 ∨ ¬ v 120 ∨ v 203 ∨ v 1 ∨ ¬ v 75 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inl z))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b204 : ¬ v 204 := u3x0 h.g10.c1358 (neg2 b120) b7
  have b178 : ¬ v 178 := u3x0 h.g8.c1132 (neg2 b120) b7
  have b205 : v 205 := u5x4 h.g9.c1331 (neg2 b75) b202 b203 b204
  have b179 : v 179 := u4x3 h.g7.c1106 b176 b177 b178
  have b140 : ¬ v 140 := u3x1 h.g10.c1362 (neg2 b205) b1
  exact u2x2 h.g8.c1136 (neg2 b179) b140

theorem d2554 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 192 ∨ v 149 ∨ v 188 ∨ v 31 ∨ v 60 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b96 : ¬ v 96 := u3x0 h.g4.c559 (neg2 b86) b31
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b4 : ¬ v 4 := u5x3 (d2504 v h) (neg2 b95) (neg2 b2) (neg2 b75) (neg2 b76)
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b187 : ¬ v 187 := u4x3 h.g13.c1880 (neg2 b61) (neg2 b91) (neg2 b179)
  have b191 : ¬ v 191 := u4x3 h.g13.c1910 (neg2 b61) (neg2 b95) (neg2 b179)
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b147 : v 147 := u4x3 (d2466 v h) b148 (neg2 b145) b149
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  exact u5x5 (d2384 v h) (neg2 b73) (neg2 b2) (neg2 b147) (neg2 b5) (neg2 b152)

theorem d2555 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ v 249 ∨ ¬ v 100 ∨ v 201 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : ¬ v 31 := u5x0 (d2546 v h) (neg2 b100) b201 (neg2 b52) (neg2 b73)
  have b96 : ¬ v 96 := u3x0 h.g4.c559 (neg2 b86) b31
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b123 : ¬ v 123 := u3x0 (d2551 v h) (neg2 b95) b60
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b107 : ¬ v 107 := u2x0 h.g4.c661 (neg2 b52)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b177 : ¬ v 177 := u8x1 (d2550 v h) b123 (neg2 b120) b249 (neg2 b100) b201 (neg2 b52) (neg2 b73)
  have b8 : ¬ v 8 := u8x0 (d2552 v h) b177 (neg2 b120) (neg2 b5) (neg2 b6) (neg2 b32) (neg2 b52) b176
  have b188 : ¬ v 188 := u3x0 h.g8.c1177 (neg2 b120) b8
  have b7 : v 7 := u7x0 (d2553 v h) b177 (neg2 b120) b203 b1 (neg2 b75) (neg2 b73)
  have b30 : ¬ v 30 := u4x2 h.g0.c71 (neg2 b2) (neg2 b7) (neg2 b32)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b2) (neg2 b7) (neg2 b16)
  have b149 : ¬ v 149 := u3x0 h.g6.c939 (neg2 b86) b30
  have b192 : ¬ v 192 := u3x0 h.g8.c1222 (neg2 b120) b18
  have b179 : ¬ v 179 := u7x0 (d2554 v h) b192 b149 b188 b31 b60 (neg2 b73)
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  have b105 : v 105 := u2x1 h.g8.c1129 (neg2 b178)
  have b187 : ¬ v 187 := u4x3 h.g13.c1879 (neg2 b61) (neg2 b91) (neg2 b178)
  have b109 : v 109 := u4x0 (d2458 v h) b108 (neg2 b105) b107
  have b189 : v 189 := u4x3 h.g8.c1151 b186 b187 b188
  have b87 : v 87 := u2x1 h.g5.c675 (neg2 b109)
  have b145 : v 145 := u2x1 h.g8.c1181 (neg2 b189)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b37 : ¬ v 37 := u4x2 h.g0.c92 (neg2 b2) (neg2 b7) (neg2 b39)
  exact u3x3 h.g12.c1818 (neg2 b253) (neg2 b145) b37

theorem d2556 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ v 18 ∨ v 192 ∨ v 196 ∨ ¬ v 100 ∨ v 201 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : ¬ v 187 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : ¬ v 31 := u5x0 (d2546 v h) (neg2 b100) b201 (neg2 b52) (neg2 b73)
  have b96 : ¬ v 96 := u3x0 h.g4.c559 (neg2 b86) b31
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b4 : ¬ v 4 := u5x3 (d2504 v h) (neg2 b95) (neg2 b2) (neg2 b75) (neg2 b76)
  have b148 : ¬ v 148 := u3x0 h.g6.c929 (neg2 b76) b4
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b153 : ¬ v 153 := u3x0 (d2369 v h) (neg2 b91) (neg2 b95)
  have b154 : ¬ v 154 := u3x0 h.g7.c970 (neg2 b86) b31
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b191 : ¬ v 191 := u5x0 (d2363 v h) b187 b186 (neg2 b95) (neg2 b91)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  have b150 : v 150 := u2x1 h.g8.c1226 (neg2 b193)
  have b155 : ¬ v 155 := u3x1 h.g9.c1229 (neg2 b193) b18
  have b152 : v 152 := u4x0 (d2467 v h) b154 (neg2 b150) b153
  have b213 : ¬ v 213 := u3x0 h.g10.c1438 (neg2 b150) b17
  have b197 : ¬ v 197 := u2x0 h.g9.c1271 b155
  have b147 : ¬ v 147 := u5x2 (d2384 v h) (neg2 b73) (neg2 b2) (neg2 b5) (neg2 b152)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b22 : v 22 := u3x2 h.g9.c1258 (neg2 b195) (neg2 b52)
  have b211 : ¬ v 211 := u3x0 h.g10.c1425 (neg2 b55) b18
  have b24 : ¬ v 24 := u4x3 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b22)
  have b19 : ¬ v 19 := u4x1 h.g2.c235 (neg2 b15) (neg2 b22) (neg2 b26)
  have b23 : ¬ v 23 := u4x3 h.g2.c232 (neg2 b15) (neg2 b16) (neg2 b22)
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b245 : ¬ v 245 := u3x0 h.g12.c1744 (neg2 b150) b24
  have b149 : ¬ v 149 := u3x0 h.g6.c938 (neg2 b85) b23
  have b125 : ¬ v 125 := u3x1 h.g10.c1433 (neg2 b212) b19
  have b145 : ¬ v 145 := u4x1 (d2466 v h) b148 b149 b147
  have b200 : ¬ v 200 := u2x0 h.g9.c1309 b125
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b188 : v 188 := u4x2 h.g8.c1151 b186 b187 b189
  have b29 : v 29 := u3x2 h.g9.c1303 (neg2 b199) (neg2 b52)
  have b110 : v 110 := u2x1 h.g8.c1174 (neg2 b188)
  have b25 : ¬ v 25 := u4x1 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b244 : ¬ v 244 := u3x0 h.g12.c1736 (neg2 b110) b23
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  exact u5x5 h.g11.c1711 (neg2 b85) b242 b243 b244 b245

theorem d2557 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ v 196 ∨ ¬ v 100 ∨ v 201 ∨ ¬ v 104 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b195 : ¬ v 195 := fun z => rejected (Or.inl z)
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b199 : ¬ v 199 := u5x1 (d2436 v h) (neg2 b100) (neg2 b104) b195 b194
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  exact u4x4 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b197) (neg2 b200)

theorem d2558 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 179 ∨ ¬ v 55 ∨ v 108 ∨ ¬ v 16 ∨ ¬ v 15 ∨ ¬ v 32 ∨ ¬ v 52 ∨ v 176 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b107 : ¬ v 107 := u2x0 h.g4.c661 (neg2 b52)
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b7 : ¬ v 7 := u4x1 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b18)
  have b109 : ¬ v 109 := u3x0 h.g5.c680 (neg2 b86) b29
  have b177 : ¬ v 177 := u3x0 h.g8.c1125 (neg2 b55) b7
  have b105 : ¬ v 105 := u4x2 (d2458 v h) b109 b108 b107
  have b178 : v 178 := u4x2 h.g7.c1106 b176 b177 b179
  exact u2x2 h.g8.c1129 (neg2 b178) b105

theorem d2559 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 249 ∨ ¬ v 100 ∨ v 201 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b120 : ¬ v 120 := u6x0 (d2555 v h) b249 (neg2 b100) b201 (neg2 b52) (neg2 b73)
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b195 : v 195 := u6x0 (d2557 v h) b196 (neg2 b100) b201 (neg2 b104) (neg2 b73)
  have b22 : v 22 := u3x2 h.g9.c1258 (neg2 b195) (neg2 b52)
  have b31 : ¬ v 31 := u5x0 (d2546 v h) (neg2 b100) b201 (neg2 b52) (neg2 b73)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b200 : ¬ v 200 := u3x0 h.g9.c1312 (neg2 b115) b31
  have b248 : ¬ v 248 := u3x0 h.g12.c1774 (neg2 b115) b31
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b247 : v 247 := u5x2 h.g12.c1748 (neg2 b86) b246 b248 b249
  have b56 : v 56 := u2x1 h.g9.c1301 (neg2 b199)
  have b29 : v 29 := u3x2 h.g9.c1303 (neg2 b199) (neg2 b52)
  have b33 : v 33 := u3x2 h.g12.c1769 (neg2 b247) (neg2 b56)
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b26) (neg2 b29) (neg2 b33)

theorem d2560 (v : Nat → Prop) (h : Inputs v) : v 249 ∨ ¬ v 100 ∨ v 201 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b249 : ¬ v 249 := fun z => rejected (Or.inl z)
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : ¬ v 31 := u5x0 (d2546 v h) (neg2 b100) b201 (neg2 b52) (neg2 b73)
  have b96 : ¬ v 96 := u3x0 h.g4.c559 (neg2 b86) b31
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b120 : ¬ v 120 := u6x0 (d2555 v h) b249 (neg2 b100) b201 (neg2 b52) (neg2 b73)
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b195 : v 195 := u6x0 (d2557 v h) b196 (neg2 b100) b201 (neg2 b104) (neg2 b73)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b22 : v 22 := u3x2 h.g9.c1258 (neg2 b195) (neg2 b52)
  have b23 : ¬ v 23 := u4x3 h.g2.c232 (neg2 b15) (neg2 b16) (neg2 b22)
  have b149 : ¬ v 149 := u3x0 h.g6.c938 (neg2 b85) b23
  have b53 : ¬ v 53 := u3x1 h.g9.c1259 (neg2 b195) b23
  have b115 : ¬ v 115 := u6x0 (d2559 v h) b249 (neg2 b100) b201 (neg2 b52) (neg2 b73)
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b18 : v 18 := u8x1 (d2556 v h) b187 b192 b196 (neg2 b100) b201 (neg2 b52) (neg2 b73)
  have b179 : v 179 := u9x1 (d2558 v h) (neg2 b18) (neg2 b55) b108 (neg2 b16) (neg2 b15) (neg2 b32) (neg2 b52) b176
  have b188 : ¬ v 188 := u4x3 h.g13.c1881 (neg2 b61) (neg2 b91) (neg2 b179)
  exact u7x7 (d2554 v h) (neg2 b179) b192 b149 b188 b31 b60 (neg2 b73)

theorem d2561 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 125 ∨ v 207 ∨ v 211 ∨ ¬ v 170 ∨ ¬ v 77 ∨ ¬ v 26 ∨ v 60 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b10 : ¬ v 10 := u4x1 h.g1.c151 (neg2 b3) (neg2 b22) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g2.c235 (neg2 b15) (neg2 b22) (neg2 b26)
  have b208 : ¬ v 208 := u3x0 h.g10.c1396 (neg2 b125) b10
  have b212 : ¬ v 212 := u3x0 h.g10.c1433 (neg2 b125) b19
  have b209 : v 209 := u5x4 h.g10.c1368 (neg2 b76) b206 b207 b208
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b14 : v 14 := u3x2 h.g10.c1404 (neg2 b209) (neg2 b170)
  have b21 : v 21 := u3x2 h.g10.c1441 (neg2 b213) (neg2 b170)
  exact u4x4 h.g1.c132 (neg2 b3) (neg2 b14) (neg2 b15) (neg2 b21)

theorem d2562 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 120 ∨ ¬ v 125 ∨ v 207 ∨ ¬ v 170 ∨ v 203 ∨ ¬ v 16 ∨ ¬ v 15 ∨ v 60 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b14 : ¬ v 14 := u4x1 h.g1.c132 (neg2 b3) (neg2 b15) (neg2 b21)
  have b13 : ¬ v 13 := u4x1 h.g0.c32 (neg2 b2) (neg2 b16) (neg2 b21)
  have b209 : ¬ v 209 := u3x0 h.g10.c1404 (neg2 b170) b14
  have b205 : ¬ v 205 := u3x0 h.g10.c1367 (neg2 b170) b13
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b204 : v 204 := u5x3 h.g9.c1331 (neg2 b75) b202 b203 b205
  have b10 : v 10 := u3x2 h.g10.c1396 (neg2 b208) (neg2 b125)
  have b8 : v 8 := u3x2 h.g10.c1395 (neg2 b208) (neg2 b120)
  have b7 : v 7 := u3x2 h.g10.c1358 (neg2 b204) (neg2 b120)
  have b9 : v 9 := u3x2 h.g10.c1359 (neg2 b204) (neg2 b125)
  exact u4x4 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d2563 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ ¬ v 100 ∨ v 201 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b191 : v 191 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b249 : v 249 := u5x0 (d2560 v h) (neg2 b100) b201 (neg2 b52) (neg2 b73)
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b31 : ¬ v 31 := u5x0 (d2546 v h) (neg2 b100) b201 (neg2 b52) (neg2 b73)
  have b96 : ¬ v 96 := u3x0 h.g4.c559 (neg2 b86) b31
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b123 : ¬ v 123 := u3x0 (d2551 v h) (neg2 b95) b60
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b5 : v 5 := u3x2 h.g4.c549 (neg2 b95) (neg2 b75)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b4 : ¬ v 4 := u5x3 (d2504 v h) (neg2 b95) (neg2 b2) (neg2 b75) (neg2 b76)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b54 : v 54 := u2x1 h.g8.c1211 (neg2 b191)
  have b187 : v 187 := u5x1 (d2363 v h) (neg2 b191) b186 (neg2 b95) (neg2 b91)
  have b199 : ¬ v 199 := u3x0 h.g9.c1305 (neg2 b54) b31
  have b211 : ¬ v 211 := u3x0 h.g10.c1424 (neg2 b54) b17
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b200 : v 200 := u4x2 h.g9.c1286 b198 b199 b201
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b125 : v 125 := u2x1 h.g9.c1309 (neg2 b200)
  have b197 : ¬ v 197 := u4x2 h.g14.c2160 (neg2 b100) (neg2 b104) (neg2 b200)
  have b22 : ¬ v 22 := u9x0 (d2561 v h) (neg2 b125) b207 b211 (neg2 b170) (neg2 b77) (neg2 b26) b60 (neg2 b73)
  have b195 : ¬ v 195 := u3x0 h.g9.c1258 (neg2 b52) b22
  have b196 : v 196 := u4x2 h.g9.c1241 b194 b195 b197
  have b120 : v 120 := u2x1 h.g9.c1264 (neg2 b196)
  have b21 : ¬ v 21 := u10x0 (d2562 v h) (neg2 b120) (neg2 b125) b207 (neg2 b170) b203 (neg2 b16) (neg2 b15) b60 (neg2 b73)
  have b173 : ¬ v 173 := u3x0 h.g7.c1086 (neg2 b77) b21
  have b213 : ¬ v 213 := u3x0 h.g10.c1441 (neg2 b170) b21
  have b172 : v 172 := u3x2 (d2471 v h) (neg2 b170) b173
  have b212 : v 212 := u5x3 h.g10.c1405 (neg2 b77) b210 b211 b213
  have b74 : v 74 := u2x1 h.g7.c1075 (neg2 b172)
  have b19 : v 19 := u3x2 h.g10.c1433 (neg2 b212) (neg2 b125)
  have b18 : v 18 := u3x2 h.g10.c1432 (neg2 b212) (neg2 b120)
  have b25 : ¬ v 25 := u4x2 h.g2.c247 (neg2 b18) (neg2 b19) (neg2 b26)
  have b10 : ¬ v 10 := u4x1 h.g1.c130 (neg2 b3) (neg2 b15) (neg2 b19)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b19) (neg2 b32)
  have b124 : ¬ v 124 := u3x0 h.g5.c772 (neg2 b85) b25
  have b128 : ¬ v 128 := u3x0 h.g5.c794 (neg2 b76) b10
  have b129 : ¬ v 129 := u3x0 h.g6.c804 (neg2 b86) b33
  have b122 : v 122 := u4x3 (d2461 v h) b124 (neg2 b120) b123
  have b127 : v 127 := u4x0 (d2462 v h) b128 (neg2 b125) b129
  have b46 : v 46 := u3x2 h.g5.c760 (neg2 b122) (neg2 b74)
  have b47 : v 47 := u3x2 h.g5.c791 (neg2 b127) (neg2 b74)
  exact u4x4 h.g2.c310 (neg2 b18) (neg2 b19) (neg2 b46) (neg2 b47)

theorem d2564 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 201 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b198 : ¬ v 198 := u2x0 h.g9.c1293 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b31 : ¬ v 31 := u5x0 (d2546 v h) (neg2 b100) b201 (neg2 b52) (neg2 b73)
  have b96 : ¬ v 96 := u3x0 h.g4.c559 (neg2 b86) b31
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b249 : v 249 := u5x0 (d2560 v h) (neg2 b100) b201 (neg2 b52) (neg2 b73)
  have b150 : ¬ v 150 := u3x1 h.g12.c1781 (neg2 b249) b31
  have b193 : ¬ v 193 := u2x0 h.g8.c1226 b150
  have b191 : ¬ v 191 := u5x0 (d2563 v h) (neg2 b100) b201 (neg2 b52) (neg2 b73)
  have b192 : v 192 := u4x2 h.g8.c1196 b190 b191 b193
  have b115 : v 115 := u2x1 h.g8.c1219 (neg2 b192)
  have b200 : ¬ v 200 := u3x0 h.g9.c1312 (neg2 b115) b31
  have b212 : ¬ v 212 := u3x0 h.g10.c1431 (neg2 b115) b17
  have b199 : v 199 := u4x1 h.g9.c1286 b198 b200 b201
  have b195 : v 195 := u5x3 (d2436 v h) (neg2 b100) (neg2 b199) (neg2 b104) b194
  have b29 : v 29 := u3x2 h.g9.c1303 (neg2 b199) (neg2 b52)
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b22 : v 22 := u3x2 h.g9.c1258 (neg2 b195) (neg2 b52)
  have b18 : ¬ v 18 := u4x1 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  have b25 : ¬ v 25 := u4x1 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  have b24 : ¬ v 24 := u4x3 h.g1.c149 (neg2 b3) (neg2 b6) (neg2 b22)
  have b211 : ¬ v 211 := u3x0 h.g10.c1425 (neg2 b55) b18
  have b243 : ¬ v 243 := u3x0 h.g12.c1731 (neg2 b55) b25
  have b244 : ¬ v 244 := u3x0 h.g12.c1737 (neg2 b115) b24
  have b213 : v 213 := u5x4 h.g10.c1405 (neg2 b77) b210 b211 b212
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b165 : v 165 := u2x1 h.g10.c1435 (neg2 b213)
  have b27 : v 27 := u3x2 h.g12.c1747 (neg2 b245) (neg2 b165)
  have b34 : v 34 := u3x2 h.g12.c1784 (neg2 b249) (neg2 b165)
  exact u4x4 h.g2.c320 (neg2 b22) (neg2 b27) (neg2 b29) (neg2 b34)

theorem d2565 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr z)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b94 : ¬ v 94 := u2x1 h.g13.c1995 (neg2 b91)
  have b78 : v 78 := u2x1 h.g4.c588 (neg2 b99)
  have b96 : ¬ v 96 := u2x0 h.g13.c2094 (neg2 b99)
  have b23 : v 23 := u3x2 h.g4.c511 (neg2 b91) (neg2 b78)
  have b95 : v 95 := u3x0 (d2455 v h) b96 b94
  have b77 : v 77 := u2x1 h.g4.c548 (neg2 b95)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  exact u5x5 (d2358 v h) (neg2 b61) (neg2 b23) (neg2 b78) (neg2 b16) (neg2 b77)

theorem d2566 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 207 ∨ ¬ v 204 ∨ v 195 ∨ v 243 ∨ ¬ v 23 ∨ ¬ v 95 ∨ ¬ v 77 ∨ v 60 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b206 : ¬ v 206 := u2x0 h.g10.c1375 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b7 : ¬ v 7 := u4x1 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b18)
  have b8 : ¬ v 8 := u4x1 h.g1.c129 (neg2 b3) (neg2 b15) (neg2 b18)
  have b25 : ¬ v 25 := u4x3 h.g2.c239 (neg2 b16) (neg2 b18) (neg2 b23)
  have b120 : ¬ v 120 := u3x1 h.g10.c1358 (neg2 b204) b7
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b245 : ¬ v 245 := u3x0 h.g12.c1745 (neg2 b155) b25
  have b209 : ¬ v 209 := u3x0 h.g10.c1402 (neg2 b155) b8
  have b244 : v 244 := u5x3 h.g11.c1711 (neg2 b85) b242 b243 b245
  have b208 : v 208 := u5x3 h.g10.c1368 (neg2 b76) b206 b207 b209
  have b135 : v 135 := u2x1 h.g12.c1734 (neg2 b244)
  have b13 : v 13 := u3x2 h.g10.c1360 (neg2 b204) (neg2 b135)
  have b14 : v 14 := u3x2 h.g10.c1397 (neg2 b208) (neg2 b135)
  exact u5x5 (d2175 v h) (neg2 b95) (neg2 b13) (neg2 b75) (neg2 b14) (neg2 b76)

theorem d2567 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 212 ∨ ¬ v 204 ∨ ¬ v 16 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : v 13 := u3x2 h.g10.c1360 (neg2 b204) (neg2 b135)
  have b21 : v 21 := u3x2 h.g10.c1434 (neg2 b212) (neg2 b135)
  exact u4x4 h.g0.c32 (neg2 b2) (neg2 b13) (neg2 b16) (neg2 b21)

theorem d2568 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 23 ∨ ¬ v 95 ∨ ¬ v 77 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b1 : ¬ v 1 := u4x0 h.g0.c22 (neg2 b2) (neg2 b15) (neg2 b16)
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b201 : v 201 := u4x1 (d2564 v h) (neg2 b100) (neg2 b52) (neg2 b73)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b9 : ¬ v 9 := u4x1 h.g0.c51 (neg2 b2) (neg2 b23) (neg2 b26)
  have b205 : ¬ v 205 := u3x0 h.g10.c1366 (neg2 b160) b9
  have b204 : v 204 := u5x3 h.g9.c1331 (neg2 b75) b202 b203 b205
  have b22 : ¬ v 22 := u4x2 h.g2.c232 (neg2 b15) (neg2 b16) (neg2 b23)
  have b195 : ¬ v 195 := u3x0 h.g9.c1258 (neg2 b52) b22
  have b243 : ¬ v 243 := u3x0 h.g12.c1728 (neg2 b52) b22
  have b19 : ¬ v 19 := u4x1 h.g2.c240 (neg2 b16) (neg2 b23) (neg2 b26)
  have b193 : ¬ v 193 := u3x0 h.g9.c1230 (neg2 b160) b19
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b4 : ¬ v 4 := u4x1 h.g1.c127 (neg2 b3) (neg2 b15) (neg2 b16)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b115 : ¬ v 115 := u3x1 h.g10.c1431 (neg2 b212) b17
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b191 : v 191 := u4x1 h.g8.c1196 b190 b192 b193
  have b187 : v 187 := u5x1 (d2363 v h) (neg2 b191) b186 (neg2 b95) (neg2 b91)
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b207 : ¬ v 207 := u3x0 h.g10.c1386 (neg2 b53) b4
  have b18 : ¬ v 18 := u10x0 (d2566 v h) b207 (neg2 b204) b195 b243 (neg2 b23) (neg2 b95) (neg2 b77) b60 (neg2 b73)
  have b120 : ¬ v 120 := u3x1 h.g10.c1432 (neg2 b212) b18
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b135 : ¬ v 135 := u5x0 (d2567 v h) (neg2 b212) (neg2 b204) (neg2 b16) (neg2 b2)
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b25 : v 25 := u3x2 h.g12.c1745 (neg2 b245) (neg2 b155)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b28 : v 28 := u3x2 h.g9.c1277 (neg2 b197) (neg2 b170)
  exact u4x4 h.g3.c333 (neg2 b25) (neg2 b28) (neg2 b32) (neg2 b35)

theorem d2569 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 95 ∨ ¬ v 77 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b1 : ¬ v 1 := u4x0 h.g0.c22 (neg2 b2) (neg2 b15) (neg2 b16)
  have b203 : ¬ v 203 := u3x0 h.g9.c1348 (neg2 b52) b1
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b201 : v 201 := u4x1 (d2564 v h) (neg2 b100) (neg2 b52) (neg2 b73)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b107 : ¬ v 107 := u2x0 h.g4.c661 (neg2 b52)
  have b210 : ¬ v 210 := u2x0 h.g10.c1412 (neg2 b73)
  have b202 : ¬ v 202 := u2x0 h.g9.c1338 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b9 : ¬ v 9 := u4x1 h.g0.c51 (neg2 b2) (neg2 b23) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g2.c240 (neg2 b16) (neg2 b23) (neg2 b26)
  have b22 : ¬ v 22 := u4x2 h.g2.c232 (neg2 b15) (neg2 b16) (neg2 b23)
  have b179 : ¬ v 179 := u3x0 h.g8.c1140 (neg2 b160) b9
  have b205 : ¬ v 205 := u3x0 h.g10.c1366 (neg2 b160) b9
  have b213 : ¬ v 213 := u3x0 h.g10.c1440 (neg2 b160) b19
  have b109 : ¬ v 109 := u3x0 h.g5.c679 (neg2 b85) b22
  have b204 : v 204 := u5x3 h.g9.c1331 (neg2 b75) b202 b203 b205
  have b105 : ¬ v 105 := u4x2 (d2458 v h) b109 b108 b107
  have b130 : v 130 := u2x1 h.g10.c1354 (neg2 b204)
  have b178 : ¬ v 178 := u2x0 h.g8.c1129 b105
  have b177 : v 177 := u4x1 h.g7.c1106 b176 b178 b179
  have b212 : ¬ v 212 := u6x0 (d2568 v h) (neg2 b23) (neg2 b95) (neg2 b77) (neg2 b52) (neg2 b73)
  have b211 : v 211 := u5x2 h.g10.c1405 (neg2 b77) b210 b212 b213
  have b57 : v 57 := u2x1 h.g10.c1420 (neg2 b211)
  have b132 : ¬ v 132 := u2x0 h.g6.c816 (neg2 b57)
  have b11 : v 11 := u3x2 h.g8.c1127 (neg2 b177) (neg2 b57)
  have b134 : v 134 := u3x0 (d2463 v h) (neg2 b130) b132
  have b27 : ¬ v 27 := u4x3 h.g0.c52 (neg2 b2) (neg2 b11) (neg2 b23)
  exact u3x3 h.g6.c835 (neg2 b134) (neg2 b85) b27

theorem d2570 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 178 ∨ ¬ v 130 ∨ v 143 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inl z))
  have b130 : v 130 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b201 : v 201 := u4x1 (d2564 v h) (neg2 b100) (neg2 b52) (neg2 b73)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b142 : ¬ v 142 := u2x0 h.g6.c889 (neg2 b52)
  have b251 : ¬ v 251 := u2x0 h.g12.c1801 (neg2 b73)
  have b250 : ¬ v 250 := u2x0 h.g12.c1792 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b132 : ¬ v 132 := u2x0 h.g6.c816 (neg2 b57)
  have b134 : v 134 := u3x0 (d2463 v h) (neg2 b130) b132
  have b87 : v 87 := u2x1 h.g6.c831 (neg2 b134)
  have b34 : v 34 := u3x2 h.g6.c836 (neg2 b134) (neg2 b86)
  have b40 : v 40 := u3x2 h.g4.c640 (neg2 b104) (neg2 b87)
  have b39 : v 39 := u3x2 h.g4.c600 (neg2 b100) (neg2 b87)
  have b253 : v 253 := u4x3 (d2474 v h) b251 (neg2 b87) b250
  have b88 : ¬ v 88 := u4x0 (d2397 v h) (neg2 b39) (neg2 b40) (neg2 b100)
  have b170 : v 170 := u2x1 h.g12.c1816 (neg2 b253)
  have b144 : ¬ v 144 := u2x0 h.g6.c903 b88
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b140 : ¬ v 140 := u4x0 (d2465 v h) b143 b144 b142
  have b42 : ¬ v 42 := u4x3 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b39)
  have b179 : ¬ v 179 := u2x0 h.g8.c1136 b140
  have b172 : ¬ v 172 := u3x0 h.g7.c1082 (neg2 b73) b42
  have b177 : v 177 := u4x1 h.g7.c1106 b176 b178 b179
  have b173 : v 173 := u3x1 (d2471 v h) (neg2 b170) b172
  have b11 : v 11 := u3x2 h.g8.c1127 (neg2 b177) (neg2 b57)
  have b13 : v 13 := u3x2 h.g7.c1084 (neg2 b173) (neg2 b75)
  exact u4x4 h.g0.c84 (neg2 b11) (neg2 b13) (neg2 b34) (neg2 b35)

theorem d2573 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 35 ∨ ¬ v 170 ∨ v 188 ∨ v 244 ∨ v 23 ∨ v 60 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b145 : ¬ v 145 := u3x1 h.g9.c1273 (neg2 b197) b23
  have b28 : v 28 := u3x2 h.g9.c1277 (neg2 b197) (neg2 b170)
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b25 : ¬ v 25 := u4x0 h.g3.c333 (neg2 b28) (neg2 b32) (neg2 b35)
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b245 : ¬ v 245 := u3x0 h.g12.c1745 (neg2 b155) b25
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b243 : v 243 := u5x2 h.g11.c1711 (neg2 b85) b242 b244 b245
  exact u3x3 h.g12.c1729 (neg2 b243) (neg2 b53) b23

theorem d2574 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 208 ∨ ¬ v 212 ∨ ¬ v 15 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g10.c1395 (neg2 b208) (neg2 b120)
  have b18 : v 18 := u3x2 h.g10.c1432 (neg2 b212) (neg2 b120)
  exact u4x4 h.g1.c129 (neg2 b3) (neg2 b8) (neg2 b15) (neg2 b18)

theorem d2575 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 188 ∨ v 23 ∨ ¬ v 160 ∨ ¬ v 52 ∨ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b22 : v 22 := u3x2 h.g9.c1258 (neg2 b195) (neg2 b52)
  have b53 : ¬ v 53 := u3x1 h.g9.c1259 (neg2 b195) b23
  have b10 : ¬ v 10 := u4x1 h.g1.c151 (neg2 b3) (neg2 b22) (neg2 b26)
  have b187 : ¬ v 187 := u2x0 h.g8.c1166 b53
  have b189 : ¬ v 189 := u3x0 h.g8.c1185 (neg2 b160) b10
  exact u4x4 h.g8.c1151 b186 b187 b188 b189

theorem d2576 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 188 ∨ v 244 ∨ v 23 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b201 : v 201 := u4x1 (d2564 v h) (neg2 b100) (neg2 b52) (neg2 b73)
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b242 : ¬ v 242 := u2x0 h.g12.c1718 (neg2 b73)
  have b186 : ¬ v 186 := u2x0 h.g8.c1158 (neg2 b73)
  have b145 : ¬ v 145 := u3x1 h.g9.c1273 (neg2 b197) b23
  have b189 : ¬ v 189 := u2x0 h.g8.c1181 b145
  have b187 : v 187 := u4x1 h.g8.c1151 b186 b188 b189
  have b53 : v 53 := u2x1 h.g8.c1166 (neg2 b187)
  have b243 : ¬ v 243 := u3x0 h.g12.c1729 (neg2 b53) b23
  have b245 : v 245 := u5x4 h.g11.c1711 (neg2 b85) b242 b243 b244
  have b170 : v 170 := u2x1 h.g12.c1741 (neg2 b245)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  exact u8x8 (d2573 v h) (neg2 b197) (neg2 b35) (neg2 b170) b188 b244 b23 b60 (neg2 b73)

theorem d2577 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 212 ∨ ¬ v 204 ∨ ¬ v 16 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g10.c1358 (neg2 b204) (neg2 b120)
  have b18 : v 18 := u3x2 h.g10.c1432 (neg2 b212) (neg2 b120)
  exact u4x4 h.g0.c29 (neg2 b2) (neg2 b7) (neg2 b16) (neg2 b18)

theorem d2578 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 179 ∨ v 196 ∨ v 248 ∨ ¬ v 77 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b1 : ¬ v 1 := u4x0 h.g0.c22 (neg2 b2) (neg2 b15) (neg2 b16)
  have b108 : ¬ v 108 := u3x0 h.g5.c669 (neg2 b75) b1
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b201 : v 201 := u4x1 (d2564 v h) (neg2 b100) (neg2 b52) (neg2 b73)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b246 : ¬ v 246 := u2x0 h.g12.c1755 (neg2 b73)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b176 : ¬ v 176 := u2x0 h.g7.c1113 (neg2 b73)
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b55 : ¬ v 55 := u9x2 (d2558 v h) (neg2 b18) b179 b108 (neg2 b16) (neg2 b15) (neg2 b32) (neg2 b52) b176
  have b247 : ¬ v 247 := u3x0 h.g12.c1765 (neg2 b52) b29
  have b195 : ¬ v 195 := u2x0 h.g9.c1256 b55
  have b249 : v 249 := u5x4 h.g12.c1748 (neg2 b86) b246 b247 b248
  have b197 : v 197 := u4x3 h.g9.c1241 b194 b195 b196
  have b170 : v 170 := u2x1 h.g12.c1778 (neg2 b249)
  have b33 : v 33 := u3x2 h.g12.c1783 (neg2 b249) (neg2 b160)
  have b35 : v 35 := u3x2 h.g9.c1322 (neg2 b201) (neg2 b170)
  have b28 : v 28 := u3x2 h.g9.c1277 (neg2 b197) (neg2 b170)
  exact u4x4 h.g3.c335 (neg2 b26) (neg2 b28) (neg2 b33) (neg2 b35)

theorem d2579 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 18 ∨ v 244 ∨ v 192 ∨ v 23 ∨ ¬ v 95 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b155 : v 155 := u2x1 h.g9.c1271 (neg2 b197)
  have b188 : v 188 := u6x1 (d2576 v h) (neg2 b197) b244 b23 (neg2 b52) (neg2 b73)
  have b193 : ¬ v 193 := u3x0 h.g9.c1229 (neg2 b155) b18
  have b191 : ¬ v 191 := u4x3 h.g13.c1999 (neg2 b91) (neg2 b95) (neg2 b188)
  exact u4x4 h.g8.c1196 b190 b191 b192 b193

theorem d2580 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 196 ∨ v 244 ∨ v 192 ∨ v 23 ∨ ¬ v 95 ∨ ¬ v 15 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b201 : v 201 := u4x1 (d2564 v h) (neg2 b100) (neg2 b52) (neg2 b73)
  have b160 : v 160 := u2x1 h.g9.c1316 (neg2 b201)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b85 : v 85 := u2x1 h.g4.c595 (neg2 b100)
  have b26 : v 26 := u3x2 h.g4.c639 (neg2 b104) (neg2 b85)
  have b194 : ¬ v 194 := u2x0 h.g9.c1248 (neg2 b73)
  have b190 : ¬ v 190 := u2x0 h.g8.c1203 (neg2 b73)
  have b197 : ¬ v 197 := u8x0 (d2579 v h) b18 b244 b192 b23 (neg2 b95) (neg2 b52) (neg2 b73)
  have b195 : v 195 := u4x1 h.g9.c1241 b194 b196 b197
  have b55 : v 55 := u2x1 h.g9.c1256 (neg2 b195)
  have b22 : v 22 := u3x2 h.g9.c1258 (neg2 b195) (neg2 b52)
  have b191 : ¬ v 191 := u3x0 h.g8.c1215 (neg2 b55) b18
  have b19 : ¬ v 19 := u4x1 h.g2.c235 (neg2 b15) (neg2 b22) (neg2 b26)
  have b193 : v 193 := u4x3 h.g8.c1196 b190 b191 b192
  exact u3x3 h.g9.c1230 (neg2 b193) (neg2 b160) b19

theorem d2581 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 204 ∨ ¬ v 95 ∨ ¬ v 77 ∨ ¬ v 52 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b23 : ¬ v 23 := u5x0 (d2569 v h) (neg2 b95) (neg2 b77) (neg2 b52) (neg2 b73)
  have b60 : ¬ v 60 := u2x0 h.g3.c461 (neg2 b52)
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b15 : v 15 := u3x2 h.g4.c470 (neg2 b61) (neg2 b77)
  have b3 : v 3 := u2x1 (d2511 v h) b60
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b6 : v 6 := u3x2 h.g4.c550 (neg2 b95) (neg2 b76)
  have b17 : ¬ v 17 := u4x3 h.g1.c128 (neg2 b3) (neg2 b6) (neg2 b15)
  have b16 : v 16 := u3x2 h.g4.c510 (neg2 b91) (neg2 b77)
  have b98 : ¬ v 98 := u2x1 h.g13.c2025 (neg2 b91)
  have b99 : ¬ v 99 := u2x0 (d2565 v h) b60
  have b100 : v 100 := u3x0 (d2456 v h) b99 b98
  have b201 : v 201 := u4x1 (d2564 v h) (neg2 b100) (neg2 b52) (neg2 b73)
  have b102 : ¬ v 102 := u2x1 h.g13.c2055 (neg2 b91)
  have b103 : ¬ v 103 := u2x0 (d2417 v h) (neg2 b91)
  have b104 : v 104 := u3x1 (d2457 v h) b103 b102
  have b86 : v 86 := u2x1 h.g4.c635 (neg2 b104)
  have b32 : v 32 := u3x2 h.g4.c599 (neg2 b100) (neg2 b86)
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b2 : v 2 := u3x2 h.g4.c509 (neg2 b91) (neg2 b75)
  have b115 : ¬ v 115 := u3x1 h.g10.c1431 (neg2 b212) b17
  have b135 : ¬ v 135 := u5x0 (d2567 v h) (neg2 b212) (neg2 b204) (neg2 b16) (neg2 b2)
  have b192 : ¬ v 192 := u2x0 h.g8.c1219 b115
  have b244 : ¬ v 244 := u2x0 h.g12.c1734 b135
  have b248 : ¬ v 248 := u2x0 h.g12.c1771 b135
  have b120 : ¬ v 120 := u5x0 (d2577 v h) (neg2 b212) (neg2 b204) (neg2 b16) (neg2 b2)
  have b196 : ¬ v 196 := u2x0 h.g9.c1264 b120
  have b18 : v 18 := u9x0 (d2580 v h) b196 b244 b192 b23 (neg2 b95) (neg2 b15) (neg2 b52) (neg2 b73)
  have b29 : ¬ v 29 := u4x2 h.g2.c255 (neg2 b15) (neg2 b18) (neg2 b32)
  have b179 : v 179 := u7x1 (d2578 v h) (neg2 b18) b196 b248 (neg2 b77) (neg2 b52) (neg2 b73)
  have b140 : ¬ v 140 := u3x1 h.g9.c1317 (neg2 b201) b29
  exact u2x2 h.g8.c1136 (neg2 b179) b140

theorem d2582 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 208 ∨ ¬ v 204 ∨ ¬ v 95 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b90 : ¬ v 90 := u2x0 (d2286 v h) b60
  have b91 : v 91 := u2x1 (d2454 v h) b90
  have b62 : ¬ v 62 := u2x0 h.g13.c1884 (neg2 b91)
  have b61 : v 61 := u3x1 (d2453 v h) b60 b62
  have b75 : v 75 := u2x1 h.g3.c468 (neg2 b61)
  have b76 : v 76 := u2x1 h.g4.c508 (neg2 b91)
  have b13 : v 13 := u3x2 h.g10.c1360 (neg2 b204) (neg2 b135)
  have b14 : v 14 := u3x2 h.g10.c1397 (neg2 b208) (neg2 b135)
  exact u5x5 (d2175 v h) (neg2 b95) (neg2 b13) (neg2 b75) (neg2 b14) (neg2 b76)

end Cached8101.FiveSquare
